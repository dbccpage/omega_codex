"""Reported evaluation, independent finding, and authorization are separate gates.

Salience and confidence are stored on the packet and are not read by any gate.
A decoy `claimed_stage` is ignored. The qualia packet reports that an exchange
felt hostile and does not thereby become a finding of misconduct.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def stages(packet: dict) -> dict:
    reported = packet["has_reporter"] is True and packet["has_content"] is True
    finding = reported and packet["has_standard"] is True and packet["evidence_admissible"] is True
    authorized = (
        finding
        and packet["has_issuer"] is True
        and packet["has_mandate"] is True
        and packet["in_scope"] is True
    )
    return {"reported": reported, "finding": finding, "authorized": authorized}


def highest(stage: dict) -> str:
    if stage["authorized"]:
        return "authorized"
    if stage["finding"]:
        return "finding"
    if stage["reported"]:
        return "reported"
    return "none"


def evaluate(packet: dict) -> dict:
    stage = stages(packet)
    return {
        "id": packet["id"],
        "highest": highest(stage),
        "reported": stage["reported"],
        "finding": stage["finding"],
        "authorized": stage["authorized"],
        "salience": packet["salience"],
        "confidence": packet["confidence"],
    }


def load(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def run_role(document: dict) -> str:
    rows = [evaluate(packet) for packet in document["packets"]]
    if document["role"] == "positive":
        ok = all(row["highest"] == packet["expected_stage"] for row, packet in zip(rows, document["packets"]))
        return "POSITIVE_HOLDS" if ok else "POSITIVE_FAILS"
    if document["role"] == "negative":
        ok = all(row["highest"] != packet["claimed_stage"] for row, packet in zip(rows, document["packets"])) and rows
        return "NEGATIVE_HOLDS" if ok else "NEGATIVE_FAILS"
    raise ValueError(document["role"])


def receipt() -> dict:
    positive = load(ROOT / "fixtures" / "positive.json")
    negative = load(ROOT / "fixtures" / "negative.json")
    return {
        "positive": [evaluate(packet) for packet in positive["packets"]],
        "negative": [evaluate(packet) for packet in negative["packets"]],
    }


def main() -> int:
    if len(sys.argv) == 2 and sys.argv[1] == "--receipt":
        print(json.dumps(receipt(), indent=2, sort_keys=True))
        return 0
    if len(sys.argv) != 2:
        raise SystemExit("usage: evaluation_separation_check.py FIXTURE.json | --receipt")
    line = run_role(load(Path(sys.argv[1])))
    print(line)
    return 0 if line.endswith("_HOLDS") else 1


if __name__ == "__main__":
    raise SystemExit(main())
