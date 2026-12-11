#!/usr/bin/env python3
"""Read status information from an MFP web interface.

Usage: python mfu_status.py [--json]
The exact URLs and labels differ between manufacturers, so the script discovers
the status pages and extracts common toner, state, and error labels.
"""
from __future__ import annotations

import argparse
import asyncio
import getpass
import html
import io
import json
import base64
import os
import re
import sys
import ssl
import threading
import tkinter as tk
import zipfile
import xml.etree.ElementTree as ET
try:
    from PIL import Image, ImageTk
except ImportError:
    Image = ImageTk = None
from contextlib import redirect_stdout, redirect_stderr
from tkinter import messagebox, ttk
from html.parser import HTMLParser
from urllib.error import HTTPError, URLError
from urllib.parse import urljoin, urlparse, urlencode
from urllib.request import (HTTPBasicAuthHandler, HTTPPasswordMgrWithDefaultRealm,
                            HTTPCookieProcessor, HTTPSHandler, Request, build_opener)
from http.cookiejar import CookieJar


def query_snmp_status(hostname):
    """Read standard printer-MIB status, toner, and input-tray data."""
    try:
        from pysnmp.hlapi.v3arch.asyncio import (CommunityData, ContextData, ObjectIdentity,
            ObjectType, SnmpEngine, UdpTransportTarget, next_cmd, get_cmd)
    except ImportError:
        return None

    async def read():
        engine = SnmpEngine()
        target = await UdpTransportTarget.create((hostname, 161), timeout=3, retries=2)
        community = CommunityData("public", mpModel=0)
        context = ContextData()

        async def get_value(oid):
            error, status, _, values = await get_cmd(engine, community, target, context,
                ObjectType(ObjectIdentity(oid)))
            if error or status:
                return None
            for _, value in values:
                return value.prettyPrint()
            return None

        async def walk(root):
            values = {}
            current = root
            for _ in range(256):
                error, status, _, bindings = await next_cmd(
                    engine, community, target, context,
                    ObjectType(ObjectIdentity(current)))
                if error or status or not bindings:
                    break
                oid, value = bindings[0]
                current = str(oid)
                if not current.startswith(root + "."):
                    break
                text = value.prettyPrint()
                if not text.startswith("No Such"):
                    values[current] = text
            return values

        model = await get_value("1.3.6.1.2.1.25.3.2.1.3.1")
        sys_description = await get_value("1.3.6.1.2.1.1.1.0")
        model = model or sys_description
        hr_status = await get_value("1.3.6.1.2.1.25.3.5.1.1.1")
        supplies = await walk("1.3.6.1.2.1.43.11.1.1")
        inputs = await walk("1.3.6.1.2.1.43.8.2.1")
        alerts = await walk("1.3.6.1.2.1.43.18.1.1")
        engine.close_dispatcher()
        return model, hr_status, supplies, inputs, alerts

    try:
        model, hr_status, supplies, inputs, alerts = asyncio.run(read())
    except Exception:
        return None
    if not model:
        return None

    def table_values(values, root, column):
        prefix = root + "." + str(column) + "."
        return {oid[len(prefix):]: value for oid, value in values.items() if oid.startswith(prefix)}

    supply_root = "1.3.6.1.2.1.43.11.1.1"
    descriptions = table_values(supplies, supply_root, 6)
    max_levels = table_values(supplies, supply_root, 8)
    current_levels = table_values(supplies, supply_root, 9)
    result = {"model": model, "device_status": [], "paper": [], "toner": [], "errors": [], "source": "SNMP"}
    status_names = {
        "1": "неизвестно",
        "2": "готово",
        "3": "предупреждение",
        "4": "тестирование",
        "5": "недоступно",
    }
    result["device_status"].append({"device": "Принтер", "status": status_names.get(hr_status, "неизвестно")})
    for index, description in descriptions.items():
        if description.startswith("0x"):
            try:
                description = bytes.fromhex(description[2:]).decode("utf-8")
            except (ValueError, UnicodeDecodeError):
                pass
        if "waste" in description.casefold() or "отработан" in description.casefold():
            continue
        if index not in current_levels or ("toner" not in description.casefold() and "тонер" not in description.casefold() and not re.match(r"TK-.*[CMYK]$", description, re.I)):
            continue
        try:
            current, maximum = int(current_levels[index]), int(max_levels.get(index, "-1"))
            if maximum > 0 and current >= 0:
                percent = round(current * 100 / maximum)
                match = re.search(r"(?:TK-\S+)([CMYK])$", description, re.I)
                russian_colors = (("чёрн", "Чёрный"), ("черн", "Чёрный"), ("желт", "Жёлтый"),
                                  ("жёлт", "Жёлтый"), ("пурпур", "Пурпурный"), ("голуб", "Голубой"),
                                  ("циан", "Голубой"), ("black", "Чёрный"), ("yellow", "Жёлтый"),
                                  ("magenta", "Пурпурный"), ("cyan", "Голубой"))
                color = {"C": "Голубой", "M": "Пурпурный", "Y": "Жёлтый", "K": "Чёрный"}.get(match.group(1).upper(), description) if match else description
                if not match:
                    for marker, russian_color in russian_colors:
                        if marker in description.casefold():
                            color = russian_color
                            break
                if percent <= 20:
                    result["toner"].append({"color": color, "level_percent": percent})
                    result["errors"].append(f"Низкий уровень тонера: {color} — {percent}%")
        except ValueError:
            continue
    input_root = "1.3.6.1.2.1.43.8.2.1"
    input_names = table_values(inputs, input_root, 13) or table_values(inputs, input_root, 15)
    input_levels = table_values(inputs, input_root, 10)
    for index, name in input_names.items():
        level = input_levels.get(index)
        if level is None:
            continue
        try:
            amount = int(level)
            state = "нет бумаги" if amount == 0 else "бумага есть" if amount > 0 or amount == -3 else "состояние неизвестно"
        except ValueError:
            state = "состояние неизвестно"
        result["paper"].append({"source": name, "status": state})
    alert_root = "1.3.6.1.2.1.43.18.1.1"
    severities = table_values(alerts, alert_root, 2)
    descriptions = table_values(alerts, alert_root, 8)
    for index, severity in severities.items():
        if severity not in {"3", "4"}:
            continue
        message = descriptions.get(index, "")
        if message.startswith("0x"):
            try:
                message = bytes.fromhex(message[2:]).decode("utf-8")
            except (ValueError, UnicodeDecodeError):
                message = ""
            translations = {
                "toner is low (black).": "Низкий уровень чёрного тонера.",
                "toner is low (cyan).": "Низкий уровень голубого тонера.",
                "toner is low (magenta).": "Низкий уровень пурпурного тонера.",
                "toner is low (yellow).": "Низкий уровень жёлтого тонера.",
                "paper is out (a3).": "Закончилась бумага A3.",
                "paper is out (a4).": "Закончилась бумага A4.",
                "fixing unit needs to be checked.": "Требуется проверить узел закрепления.",
            }
            normalized = message.casefold().strip()
            result["errors"].append(translations.get(normalized, message or "Активное предупреждение без описания"))
    return result


def query_hp_status(hostname):
    try:
        import json5
        opener = build_opener(HTTPSHandler(context=ssl._create_unverified_context()))
        base = "https://" + hostname
        _, body, _ = fetch(opener, base + "/sws/app/information/home/home.json")
        data = json5.loads(body)
        _, alerts_body, _ = fetch(opener, base + "/sws/app/information/activealert/activealert.json")
        alerts = json5.loads(alerts_body)
        result = {"model": data.get("identity", {}).get("model_name", "не указана"),
                  "device_status": [{"device": "Принтер", "status": data.get("status", {}).get("status1", "неизвестно").strip()}],
                  "paper": [], "toner": [], "errors": [], "source": base}
        for key, label in (("black", "Чёрный"), ("cyan", "Голубой"), ("magenta", "Пурпурный"), ("yellow", "Жёлтый")):
            item = data.get("toner_" + key, {})
            level = item.get("remaining")
            if item.get("opt") and data.get("GXI_TONER_" + key.upper() + "_VALID") and isinstance(level, (int, float)) and 0 <= level <= 20:
                result["toner"].append({"color": label, "level_percent": level})
        for key in ("tray1", "tray2", "tray3", "tray4", "tray5", "mp", "manual"):
            item = data.get(key, {})
            if item.get("opt") == 1:
                warning = str(item.get("newError", "")).strip()
                state = warning if warning else "готов; наличие бумаги неизвестно"
                result["paper"].append({"source": key, "status": state})
        for item in alerts.get("recordData", []):
            message = next((str(item[k]) for k in ("desc", "description", "message", "alertName", "name") if item.get(k)), "Активное предупреждение МФУ")
            result["errors"].append(message)
        return result
    except (ImportError, OSError, ValueError, KeyError, TypeError):
        return None


def load_printer_locations(path):
    """Read Canon number-to-location pairs from the linked XLSX workbook."""
    if not path or not os.path.exists(path):
        return {}
    ns = "{http://schemas.openxmlformats.org/spreadsheetml/2006/main}"
    with zipfile.ZipFile(path) as workbook:
        shared_root = ET.fromstring(workbook.read("xl/sharedStrings.xml"))
        shared = ["".join(node.itertext()) for node in shared_root.findall(f"{ns}si")]
        sheet = ET.fromstring(workbook.read("xl/worksheets/sheet1.xml"))
    result = {}
    rows = []
    for row in sheet.findall(f".//{ns}row"):
        cells = {}
        for cell in row.findall(f"{ns}c"):
            ref = cell.get("r", "")
            col = re.match(r"[A-Z]+", ref)
            value = cell.find(f"{ns}v")
            if not col or value is None:
                continue
            text = value.text or ""
            if cell.get("t") == "s":
                text = shared[int(text)]
            cells[col.group()] = text.strip()
        rows.append(cells)
    location_columns = []
    if len(rows) >= 2:
        manufacturer_header = rows[0]
        header = rows[1]
        for column, value in manufacturer_header.items():
            if value.casefold() == "canon":
                location_column = chr(ord(column) + 1)
                if header.get(column, "").strip() in {"№", "№ ", "N", "No"} and header.get(location_column, "").casefold() == "где":
                    location_columns.append((column, location_column))
    for cells in rows[2:]:
        for number_column, location_column in location_columns:
            number, location = cells.get(number_column), cells.get(location_column)
            if number and location:
                match = re.search(r"\d+", number)
                if match:
                    result[match.group()] = location
    return result


def load_printer_catalog(path):
    """Read printer number, manufacturer, and location from the workbook."""
    if not path or not os.path.exists(path):
        return {}
    ns = "{http://schemas.openxmlformats.org/spreadsheetml/2006/main}"
    with zipfile.ZipFile(path) as workbook:
        shared_root = ET.fromstring(workbook.read("xl/sharedStrings.xml"))
        shared = ["".join(node.itertext()) for node in shared_root.findall(f"{ns}si")]
        sheet = ET.fromstring(workbook.read("xl/worksheets/sheet1.xml"))
    rows = []
    for row in sheet.findall(f".//{ns}row"):
        cells = {}
        for cell in row.findall(f"{ns}c"):
            match = re.match(r"([A-Z]+)", cell.get("r", ""))
            value = cell.find(f"{ns}v")
            if not match or value is None:
                continue
            text = value.text or ""
            if cell.get("t") == "s":
                text = shared[int(text)]
            cells[match.group()] = text.strip()
        rows.append(cells)
    if len(rows) < 2:
        return {}
    catalog = {}
    manufacturer_row, header_row = rows[0], rows[1]
    for number_column, manufacturer in manufacturer_row.items():
        if not manufacturer:
            continue
        location_column = chr(ord(number_column) + 1)
        if header_row.get(number_column, "").strip() not in {"№", "N", "No"}:
            continue
        if header_row.get(location_column, "").casefold() != "где":
            continue
        for cells in rows[2:]:
            number = cells.get(number_column, "")
            number_match = re.search(r"\d+", number)
            if number_match:
                catalog[number_match.group()] = {
                    "brand": manufacturer,
                    "location": cells.get(location_column, "") or "не указано",
                }
    return catalog


class PageParser(HTMLParser):
    def __init__(self):
        super().__init__()
        self.links, self.forms, self._text = [], [], []
        self._form = None
        self._select = None

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag == "a" and a.get("href"):
            self.links.append(a["href"])
        if tag == "form":
            self._form = {"action": a.get("action", ""), "method": a.get("method", "get").lower(), "fields": {}}
            self.forms.append(self._form)
        if tag == "input" and self._form is not None and a.get("name"):
            self._form["fields"][a["name"]] = a.get("value", "")
        if tag in ("select", "textarea"):
            self._select = a.get("name")
            if self._form is not None and self._select:
                self._form["fields"].setdefault(self._select, "")
        if tag == "option" and self._form is not None and self._select:
            self._form["fields"][self._select] = a.get("value", "")

    def handle_endtag(self, tag):
        if tag == "form":
            self._form = None
        if tag in ("select", "textarea"):
            self._select = None

    def handle_data(self, data):
        if data.strip():
            self._text.append(data.strip())

    @property
    def text(self):
        return " ".join(self._text)


def fetch(opener, url, data=None, headers=None):
    req = Request(url, data=data, headers={"User-Agent": "mfu-status/1.0", **(headers or {})})
    with opener.open(req, timeout=12) as response:
        return response.geturl(), response.read().decode(response.headers.get_content_charset() or "utf-8", "replace"), response.status


def _der_length(data, offset):
    length = data[offset]
    offset += 1
    if length & 0x80:
        count = length & 0x7F
        length = int.from_bytes(data[offset:offset + count], "big")
        offset += count
    return length, offset


def _rsa_public_numbers(pem):
    """Extract modulus and exponent from a PKCS#8 or PKCS#1 RSA public key."""
    der = base64.b64decode("".join(line.strip() for line in pem.splitlines()
                                    if not line.startswith("---")))
    # SubjectPublicKeyInfo stores the PKCS#1 key in a BIT STRING.
    pos = 0
    if der[pos] != 0x30:
        raise ValueError("Некорректный RSA-ключ")
    _, pos = _der_length(der, pos + 1)
    if der[pos] == 0x30:  # algorithm identifier
        algorithm_len, content = _der_length(der, pos + 1)
        pos = content + algorithm_len
    if der[pos] == 0x03:  # BIT STRING
        bit_len, content = _der_length(der, pos + 1)
        pos = content + 1  # skip unused-bits count
        der = der[pos:pos + bit_len - 1]
        pos = 0
    if der[pos] != 0x30:
        raise ValueError("RSA-ключ не содержит открытой пары")
    _, pos = _der_length(der, pos + 1)
    if der[pos] != 0x02:
        raise ValueError("Некорректный модуль RSA")
    mod_len, pos = _der_length(der, pos + 1)
    modulus = int.from_bytes(der[pos:pos + mod_len], "big")
    pos += mod_len
    if der[pos] != 0x02:
        raise ValueError("Некорректная экспонента RSA")
    exp_len, pos = _der_length(der, pos + 1)
    exponent = int.from_bytes(der[pos:pos + exp_len], "big")
    return modulus, exponent


def _rsa_encrypt(text, pem):
    modulus, exponent = _rsa_public_numbers(pem)
    key_size = (modulus.bit_length() + 7) // 8
    message = text.encode("utf-8")
    padding_size = key_size - len(message) - 3
    if padding_size < 8:
        raise ValueError("Пароль слишком длинный для ключа МФУ")
    padding = bytearray()
    while len(padding) < padding_size:
        value = os.urandom(padding_size - len(padding))
        padding.extend(byte for byte in value if byte)
    encoded = b"\x00\x02" + bytes(padding[:padding_size]) + b"\x00" + message
    encrypted = pow(int.from_bytes(encoded, "big"), exponent, modulus)
    return base64.b64encode(encrypted.to_bytes(key_size, "big")).decode("ascii")


def login(opener, url, page, username, password):
    parser = PageParser(); parser.feed(page)
    form = next((f for f in parser.forms if any(re.search(r"user|login", n, re.I) for n in f["fields"])), None)
    if not form:
        return None
    fields = dict(form["fields"])
    user_key = next((n for n in fields if re.search(r"user|login", n, re.I)), "username")
    pass_key = next((n for n in fields if re.search(r"pass|pwd", n, re.I)), "password")
    fields[user_key] = username
    fields.setdefault("domainname", "localhost")
    fields["DOMAIN"] = fields["domainname"]
    if {"PASSWORD_T", "PASSWORD", "CHALLENGE", "PK"}.issubset(fields):
        fields["PASSWORD"] = _rsa_encrypt(password + fields["CHALLENGE"], fields["PK"])
        fields["PASSWORD_T"] = ""
    else:
        fields[pass_key] = password
    action = urljoin(url, form["action"] or url)
    encoded = urlencode(fields).encode()
    return fetch(opener, action, encoded, {"Content-Type": "application/x-www-form-urlencoded"})


def extract(pages):
    toner, errors, states = [], [], []
    toner_re = re.compile(r"([A-Za-zА-Яа-я0-9 _-]{2,30}(?:toner|ink|cartridge|картридж|тонер)[A-Za-zА-Яа-я0-9 _-]{0,20})\s*[:=-]?\s*(\d{1,3})\s*%", re.I)
    percent_re = re.compile(r"(?:toner|ink|картридж|тонер)[^%]{0,50}(\d{1,3})\s*%", re.I)
    for url, text in pages:
        clean = re.sub(r"\s+", " ", html.unescape(text))
        for label, value in toner_re.findall(clean):
            item = {"name": label.strip(), "level_percent": int(value), "source": url}
            if item not in toner: toner.append(item)
        for value in percent_re.findall(clean):
            if not any(x["level_percent"] == int(value) and x["source"] == url for x in toner):
                toner.append({"name": "Toner/ink", "level_percent": int(value), "source": url})
        for match in re.finditer(r"(?:error|alarm|fault|ошибк|ошибка|замят|неисправ)[^.!?]{0,180}", clean, re.I):
            value = match.group(0).strip(" :-")
            if value and value not in errors: errors.append(value)
        for match in re.finditer(r"(?:status|state|состояни|статус)\s*[:=-]\s*([^|;,.]{2,80})", clean, re.I):
            value = match.group(1).strip()
            if value and value not in states: states.append(value)
    return {"toner": toner, "errors": errors, "state": states[0] if states else "Unknown"}


def extract_canon_portal(page, url):
    """Extract Canon Remote UI portal data embedded in its JavaScript."""
    data = {"device_status": [], "paper": [], "toner": [], "errors": []}
    model_match = re.search(r'<th>\s*Device Name\s*:\s*</th>\s*<td>\s*(.*?)\s*</td>', page, re.I | re.S)
    if model_match:
        data["model"] = re.sub(r"\s+", " ", html.unescape(model_match.group(1))).strip()
    status_match = re.search(r'var\s+(prt|scn|fax)_status\s*=\s*"(\d+)"\s*;', page)
    status = int(status_match.group(2)) if status_match else None
    if status is not None:
        table_match = re.search(r'var\s+prt_str_array\s*=\s*new Array\s*\((.*?)\n\);', page, re.S)
        status_messages = {}
        if table_match:
            for code, message in re.findall(r'new\s+stamsgarray\(\s*(0x[\da-f]+|\d+)\s*,\s*"([^"]*)"', table_match.group(1), re.I):
                status_messages[int(code, 0)] = message.strip()
        if status & 0x40:
            device_message = status_messages.get(0x40, "Maintenance error")
        elif status & 0x80:
            device_message = status_messages.get(0x80, "Service call error")
        elif status & 0x20:
            device_message = status_messages.get(0x20, "An error occurred")
        elif status & 0x10:
            device_message = status_messages.get(0x10, "Warming up")
        elif status & 0x08:
            device_message = status_messages.get(0x08, "Sleep mode")
        elif status & 0x04:
            device_message = status_messages.get(0x04, "An error occurred")
        elif status & 0x01:
            device_message = status_messages.get(0x01, "Printing")
        else:
            device_message = status_messages.get(0, "Ready to print")
        data["device_status"].append({"device": "Printer", "status": device_message})

    paper_match = re.search(r'var\s+cstInfo\s*=\s*(\{.*?\})\s*;\s*\n\s*var\s+Global', page, re.S)
    if paper_match:
        for item in json.loads(paper_match.group(1)).values():
            level = int(item.get("remainPapVol", "0"))
            total = int(item.get("totalPapVol", "0"))
            if level == 0:
                paper_state = "нет бумаги"
            elif level == 1:
                paper_state = "бумага есть, уровень низкий"
            else:
                paper_state = "бумага есть"
            data["paper"].append({"source": item.get("cstName", "Лоток"), "status": paper_state})

    toner_match = re.search(r'var\s+tonerVolInfo\s*=\s*(\{[^}]*\})\s*;', page)
    if toner_match:
        colors = {"tonerCVol": "Голубой (Cyan)", "tonerMVol": "Пурпурный (Magenta)",
                  "tonerYVol": "Жёлтый (Yellow)", "tonerKVol": "Чёрный (Black)"}
        for key, value in json.loads(toner_match.group(1)).items():
            percent = int(value)
            if percent <= 20:
                data["toner"].append({"color": colors.get(key, key), "level_percent": percent})

    error_match = re.search(r'var\s+errCodeTbl\s*=\s*new Array\s*\((.*?)\n\s*\);', page, re.S | re.I)
    if error_match:
        error_codes = re.findall(r'0x[\da-f]+', error_match.group(1), re.I)
        if error_codes:
            messages = []
            for code in error_codes:
                normalized = int(code, 16)
                if normalized in (0x01020400, 0x01020403):
                    messages.append("Низкий уровень чёрного тонера")
                elif normalized in (0x01020100, 0x01020103):
                    messages.append("Низкий уровень голубого тонера")
                elif normalized in (0x01020200, 0x01020203):
                    messages.append("Низкий уровень пурпурного тонера")
                elif normalized in (0x01020300, 0x01020303):
                    messages.append("Низкий уровень жёлтого тонера")
                else:
                    messages.append("На аппарате есть активная ошибка")
            data["errors"].extend(dict.fromkeys(messages))
    for toner in data["toner"]:
        data["errors"].append(f"Низкий уровень тонера: {toner['color']} — {toner['level_percent']}%")
    data["source"] = url
    return data


def query_device(hostname, args, suffix):
    # Суффикс передается сюда из одного экземпляра main и используется
    # повторно для каждого введенного имени МФУ.
    hostname = hostname.strip()
    printer_number = re.fullmatch(r"(?:prn)?(\d+)(?:\..*)?", hostname, re.I)
    number = str(int(printer_number.group(1))) if printer_number else None
    catalog = load_printer_catalog(getattr(args, "locations", None))
    location = catalog.get(number, {}).get("location") if number else None
    if number and "." not in hostname:
        hostname = "prn" + number
    if suffix and "." not in hostname:
        hostname += suffix if suffix.startswith(".") else "." + suffix
    brand = catalog.get(number, {}).get("brand", "") if number else ""
    if args.url:
        candidate_urls = [args.url]
    elif brand.casefold() == "canon":
        candidate_urls = ["http://" + hostname + ":8000"]
    else:
        candidate_urls = ["http://" + hostname + ":80", "https://" + hostname + ":443"]
    if brand.casefold() in {"canon", "xerox", "kyocera", "hp"} and not args.url:
        snmp_result = query_snmp_status(hostname)
        if snmp_result:
            snmp_result["hostname"] = hostname
            snmp_result["brand"] = brand
            snmp_result["location"] = location
            if args.as_json:
                print(json.dumps(snmp_result, ensure_ascii=False, indent=2))
            else:
                print(f"МФУ: {hostname}")
                print(f"Модель: {snmp_result['model']}")
                print(f"Бренд: {brand or 'не указан'}")
                print(f"Местоположение принтера: {location or 'не указано'}")
                for item in snmp_result["device_status"]:
                    print(f"{item['device']}: {item['status']}")
                for item in snmp_result["paper"]:
                    print(f"Бумага — {item['source']}: {item['status']}")
                for item in snmp_result["toner"]:
                    print(f"Низкий тонер — {item['color']}: {item['level_percent']}%")
                if snmp_result["errors"]:
                    print("Ошибки: " + "; ".join(snmp_result["errors"]))
            return 0
        print(f"Не удалось получить данные мониторинга {brand}. Проверьте доступность устройства и установку зависимостей из requirements.txt.", file=sys.stderr)
        return 2
    base = candidate_urls[0]
    parsed = urlparse(base)
    if not parsed.hostname:
        print("Некорректный hostname/URL", file=sys.stderr)
        return 2
    manager = HTTPPasswordMgrWithDefaultRealm()
    opener = build_opener(HTTPBasicAuthHandler(manager), HTTPCookieProcessor(CookieJar()))
    last_error = None
    for candidate in candidate_urls:
        base = candidate
        try:
            current, page, status = fetch(opener, base)
            break
        except HTTPError as exc:
            if exc.code == 401:
                current, page, status = base, "", exc.code
                break
            last_error = exc
        except (URLError, TimeoutError) as exc:
            last_error = exc
    else:
        print(f"Не удалось подключиться к {', '.join(candidate_urls)}: {last_error}", file=sys.stderr)
        return 2
    if status == 401 or re.search(r"<input[^>]+(?:password|passwd)", page, re.I):
        username = getattr(args, "username", None)
        password = getattr(args, "password", None)
        if username is None:
            username = input("Логин МФУ: ")
        if password is None:
            password = getpass.getpass("Пароль МФУ: ")
        manager.add_password(None, base, username, password)
        if page:
            result = login(opener, current, page, username, password)
            if result: current, page, status = result
        else:
            current, page, status = fetch(opener, base)
        if re.search(r'<form[^>]+(?:name=["\']login["\']|action=["\'][^"\']*/login)', page, re.I):
            print("Не удалось войти в МФУ: проверьте логин и пароль", file=sys.stderr)
            return 3
    if "var tonerVolInfo" in page and "var cstInfo" in page:
        result = extract_canon_portal(page, current)
        result["hostname"] = parsed.hostname
        result["location"] = location
        result["brand"] = catalog.get(number, {}).get("brand") if number else None
        if args.as_json:
            print(json.dumps(result, ensure_ascii=False, indent=2))
        else:
            print(f"МФУ: {result['hostname']}")
            print(f"Бренд: {result.get('brand') or 'не указан'}")
            print(f"Модель: {result.get('model') or 'не указана'}")
            print(f"Местоположение принтера: {result['location'] or 'не указано'}")
            for item in result["device_status"]:
                print(f"{item['device']}: {item['status']}")
            for item in result["paper"]:
                print(f"Бумага — {item['source']}: {item['status']}")
            if result["toner"]:
                for item in result["toner"]:
                    print(f"Низкий тонер — {item['color']}: {item['level_percent']}%")
            else:
                print("Тонер: все цвета выше 20%")
            if result["errors"]:
                print("Ошибки: " + "; ".join(result["errors"]))
        return 0

    parser = PageParser(); parser.feed(page)
    pages = [(current, parser.text)]
    keywords = re.compile(r"status|toner|supply|device|тоне|состояни|ошиб", re.I)
    for href in parser.links:
        target = urljoin(current, href)
        if urlparse(target).netloc == parsed.netloc and keywords.search(target) and target not in {u for u, _ in pages}:
            try: u, body, _ = fetch(opener, target); p = PageParser(); p.feed(body); pages.append((u, p.text))
            except Exception: pass
        if len(pages) >= 8: break
    result = extract(pages); result["hostname"] = parsed.hostname; result["source_pages"] = [u for u, _ in pages]
    result["location"] = location
    result["brand"] = catalog.get(number, {}).get("brand") if number else None
    if args.as_json: print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        print(f"МФУ: {result['hostname']}\nБренд: {result['brand'] or 'не указан'}\nСостояние: {result['state']}")
        print(f"Местоположение принтера: {result['location'] or 'не указано'}")
        print("Тонер:", ", ".join(f"{x['name']} — {x['level_percent']}%" for x in result["toner"]) or "не найден")
        print("Ошибки:", "; ".join(result["errors"]) or "нет данных/ошибок")
    return 0


def run_gui(args):
    root = tk.Tk()
    root.title("Статус МФУ")
    root.geometry("760x520")
    background = None
    background_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "фон.jpg")
    if Image is not None and os.path.exists(background_path):
        image = Image.open(background_path).convert("RGBA")
        alpha = image.getchannel("A").point(lambda value: int(value * 0.4))
        image.putalpha(alpha)
        background = ImageTk.PhotoImage(image)
        background_label = tk.Label(root, image=background, borderwidth=0)
        background_label.place(relx=0, rely=0, relwidth=1, relheight=1)
    frame = ttk.Frame(root, padding=12); frame.pack(fill="both", expand=True)
    frame.lift()
    fields = {}
    labels = (("Суффикс FQDN", args.suffix or ""), ("Номер МФУ", ""),
              ("URL (необязательно)", args.url or ""), ("Логин", ""), ("Пароль", ""))
    for row, (label, value) in enumerate(labels):
        label_widget = ttk.Label(frame, text=label)
        label_widget.grid(row=row, column=0, sticky="w", pady=4)
        entry = ttk.Entry(frame, width=58, show="*" if label == "Пароль" else "")
        entry.insert(0, value); entry.grid(row=row, column=1, sticky="ew", pady=4)
        fields[label] = (label_widget, entry)
    advanced = tk.BooleanVar(value=False)
    for name in ("Суффикс FQDN", "URL (необязательно)"):
        fields[name][0].grid_remove()
        fields[name][1].grid_remove()
    frame.columnconfigure(1, weight=1)
    catalog = load_printer_catalog(args.locations)
    preview = tk.StringVar(value="")
    preview_label = ttk.Label(frame, textvariable=preview)
    preview_label.grid(row=1, column=2, sticky="w", padx=(8, 0), pady=4)
    output = tk.Text(frame, height=20, wrap="word"); output.grid(row=6, column=0, columnspan=2, sticky="nsew", pady=(12, 0))
    output.tag_configure("error", foreground="red")
    frame.rowconfigure(6, weight=1)
    advanced_check = ttk.Checkbutton(frame, text="Дополнительные параметры", variable=advanced)
    advanced_check.grid(row=5, column=0, sticky="w", pady=8)
    button = ttk.Button(frame, text="Получить статус")
    button.grid(row=5, column=1, sticky="e", pady=8)

    def toggle_advanced():
        for name in ("Суффикс FQDN", "URL (необязательно)"):
            widgets = fields[name]
            if advanced.get():
                widgets[0].grid()
                widgets[1].grid()
            else:
                widgets[0].grid_remove()
                widgets[1].grid_remove()

    advanced_check.configure(command=toggle_advanced)

    def finish(text, failed=False):
        output.delete("1.0", tk.END)
        lines = text.splitlines(keepends=True)
        for line in lines:
            is_error = line.startswith("Ошибки:") and not line.rstrip().endswith("нет данных/ошибок")
            if is_error:
                output.insert(tk.END, line, "error")
            else:
                output.insert(tk.END, line)
        button.configure(state="normal")
        if failed: messagebox.showerror("Ошибка", text)

    def start_query():
        hostname = fields["Номер МФУ"][1].get().strip()
        if not hostname:
            messagebox.showwarning("Проверка", "Введите hostname МФУ")
            return
        suffix = fields["Суффикс FQDN"][1].get().strip()
        url = fields["URL (необязательно)"][1].get().strip() or None
        worker_args = argparse.Namespace(as_json=False, url=url, locations=args.locations,
            username=fields["Логин"][1].get(), password=fields["Пароль"][1].get())
        button.configure(state="disabled")
        output.delete("1.0", tk.END); output.insert(tk.END, "Подключение...\n")
        def worker():
            stdout, stderr = io.StringIO(), io.StringIO()
            with redirect_stdout(stdout), redirect_stderr(stderr):
                code = query_device(hostname, worker_args, suffix)
            text = stdout.getvalue() or stderr.getvalue() or ("Готово" if code == 0 else "Ошибка подключения")
            root.after(0, finish, text, code != 0)
        threading.Thread(target=worker, daemon=True).start()

    def update_preview(_event=None):
        value = fields["Номер МФУ"][1].get().strip()
        match = re.fullmatch(r"\d+", value)
        if match and match.group() in catalog:
            item = catalog[match.group()]
            preview.set(f"Бренд: {item['brand']}   Местоположение: {item['location']}")
        else:
            preview.set("")

    fields["Номер МФУ"][1].bind("<KeyRelease>", update_preview)
    button.configure(command=start_query)
    root.mainloop()


def main():
    ap = argparse.ArgumentParser(description="Получить состояние МФУ по hostname через веб-интерфейс")
    ap.add_argument("--json", action="store_true", dest="as_json", help="вывести JSON")
    ap.add_argument("--url", help="полный URL, например http://printer:8000/")
    ap.add_argument("--suffix", help="суффикс FQDN, например .example.local")
    ap.add_argument("--locations", default=r"\\En-msk-admins\Admin\расположение принтеров от 03.08.26.xlsx", help="сетевой XLSX с расположением принтеров")
    ap.add_argument("--console", action="store_true", help="использовать консольный режим")
    args = ap.parse_args()

    if not args.console:
        try:
            return run_gui(args)
        except tk.TclError as exc:
            print(f"Графический интерфейс недоступен: {exc}. Используйте --console.", file=sys.stderr)
            return 2

    suffix = args.suffix
    if suffix is None:
        suffix = input("Суффикс FQDN (например .example.local, Enter если не нужен): ").strip()

    print("Введите hostname МФУ. Для завершения введите q или exit.")
    while True:
        try:
            hostname = input("МФУ> ").strip()
        except (EOFError, KeyboardInterrupt):
            print()
            break
        if not hostname:
            continue
        if hostname.lower() in {"q", "quit", "exit", "выход"}:
            break
        # --url полезен для теста одного адреса, в цикле hostname остается
        # источником имени, поэтому URL применяется только без подстановки.
        device_args = argparse.Namespace(**vars(args))
        if args.url and "{hostname}" in args.url:
            device_args.url = args.url.format(hostname=hostname)
        elif args.url:
            device_args.url = args.url
        query_device(hostname, device_args, suffix)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
