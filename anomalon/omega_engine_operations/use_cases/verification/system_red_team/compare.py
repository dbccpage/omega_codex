"""Compare executed attack receipts without treating missing evidence as repair."""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
STATES = {"PASS", "FAIL", "BLOCKED", "ERROR", "UNVERIFIED"}


def cases(receipt: dict) -> dict[str, dict]:
    if (receipt.get("schema") != "omega.system-red-team.attacks.v1"
            or receipt.get("authority_effect") != "None"
            or not HEX40.fullmatch(receipt.get("subject_commit", ""))
            or not HEX40.fullmatch(receipt.get("harness_commit", ""))):
        raise ValueError("ATTACK_RECEIPT_IDENTITY")
    if (not receipt.get("source_clean")
            or not receipt.get("source_state_unchanged")
            or receipt.get("execution_status") != "EXECUTED"):
        raise ValueError("CLEAN_COMPLETED_RECEIPT_REQUIRED")
    rows = receipt.get("cases")
    if not isinstance(rows, list) or not rows:
        raise ValueError("EMPTY_ATTACK_POPULATION")
    result = {}
    for row in rows:
        if row.get("id") in result or not row.get("id"):
            raise ValueError("DUPLICATE_OR_MISSING_CASE")
        if any(row.get(key) not in STATES for key in (
            "security_status", "positive_control", "recovery_status"
        )):
            raise ValueError("UNKNOWN_CASE_STATUS")
        if row.get("execution_status") not in {"EXECUTED", "ERROR", "BLOCKED"}:
            raise ValueError("UNKNOWN_EXECUTION_STATUS")
        if not HEX64.fullmatch(row.get("witness_definition_sha256", "")):
            raise ValueError("WITNESS_IDENTITY_REQUIRED")
        result[row["id"]] = row
    return result


def healthy(row: dict) -> bool:
    return row["execution_status"] == "EXECUTED" and all(
        row[key] == "PASS" for key in
        ("security_status", "positive_control", "recovery_status")
    )


def compare(before: dict, after: dict) -> dict:
    old, new = cases(before), cases(after)
    results = []
    for identity in sorted(old.keys() | new.keys()):
        first, last = old.get(identity), new.get(identity)
        if last is None or last["execution_status"] != "EXECUTED":
            status = "UNVERIFIED"
        elif first is None:
            status = "NEWLY_DISCOVERED" if last["security_status"] == "FAIL" else "NEW_CASE"
        elif first["witness_definition_sha256"] != last["witness_definition_sha256"]:
            status = "UNVERIFIED"
        elif first["execution_status"] != "EXECUTED" or first["positive_control"] != "PASS":
            status = "UNVERIFIED"
        elif healthy(last):
            status = "FIXED" if first["security_status"] == "FAIL" else (
                "STILL_PASSING" if healthy(first) else "VERIFIED_NOW"
            )
        elif last["security_status"] == "FAIL":
            status = "REGRESSED" if healthy(first) else "STILL_FAILING"
        else:
            status = "UNVERIFIED"
        results.append({"id": identity, "status": status})
    return {
        "schema": "omega.system-red-team.comparison.v1",
        "authority_effect": "None", "before": before["subject_commit"],
        "after": after["subject_commit"], "cases": results,
        "removed_cases": sorted(old.keys() - new.keys()),
        "nonclaim": "Only the identical named cases were compared; no security certification.",
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", type=Path, required=True)
    parser.add_argument("--after", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    if args.output.exists():
        raise ValueError("NEW_COMPARISON_OUTPUT_REQUIRED")
    result = compare(load_receipt(args.before.read_bytes()), load_receipt(args.after.read_bytes()))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result))
    return 0


def load_receipt(raw: bytes) -> dict:
    def unique(pairs):
        row = {}
        for key, value in pairs:
            if key in row:
                raise ValueError("DUPLICATE_RECEIPT_KEY")
            row[key] = value
        return row
    def invalid_constant(value):
        raise ValueError("NONFINITE_RECEIPT_VALUE:" + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid_constant)


if __name__ == "__main__":
    raise SystemExit(main())
