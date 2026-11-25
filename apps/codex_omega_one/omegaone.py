"""Check one OmegaOne finite handoff judgment from JSON on standard input."""

import json
import sys


def naturals(values):
    return isinstance(values, list) and all(type(x) is int and x >= 0 for x in values)


def valid_sheet(sheet):
    if not isinstance(sheet, dict) or set(sheet) - {"scope", "frame", "edge", "roster"}:
        return False
    if type(sheet.get("scope")) is not int or sheet["scope"] < 0:
        return False
    if not naturals(sheet.get("frame")) or sheet["frame"] != [60, 62]:
        return False
    if "edge" in sheet and (not naturals(sheet["edge"]) or len(sheet["edge"]) != 2):
        return False
    return "roster" not in sheet or naturals(sheet["roster"])


def accepts(record):
    if not isinstance(record, dict) or set(record) != {"claim", "sheets"}:
        return False
    sheets = record["sheets"]
    if not isinstance(sheets, list) or len(sheets) != 2 or not all(map(valid_sheet, sheets)):
        return False
    left, right = sheets
    if left["scope"] != right["scope"]:
        return False
    if record["claim"] == "mark":
        return True
    if record["claim"] not in ("edge", "whole") or "edge" not in left or "edge" not in right:
        return False
    endpoints = set(left["edge"])
    if len(endpoints) != 2 or set(right["edge"]) != endpoints:
        return False
    if record["claim"] == "edge":
        return True
    return all("roster" in sheet and set(sheet["roster"]) == endpoints for sheet in sheets)


def unique_fields(pairs):
    record = {}
    for key, value in pairs:
        if key in record:
            raise ValueError("duplicate field")
        record[key] = value
    return record


if __name__ == "__main__":
    try:
        accepted = accepts(json.load(sys.stdin, object_pairs_hook=unique_fields))
    except (ValueError, RecursionError):
        accepted = False
    print("accepted" if accepted else "refused")
    sys.exit(0 if accepted else 1)
