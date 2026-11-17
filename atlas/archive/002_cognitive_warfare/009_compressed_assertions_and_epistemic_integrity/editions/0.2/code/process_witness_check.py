"""Process-witness classification for a failed assertion.

The public hashes alone do not determine the class. A self-reported intent
without an independent trace stays unclassified. Authority stays none; a
record that names another effect is not accepted.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def classify(record: dict) -> str:
    if record["replay_hash"] != record["source_hash"]:
        return "unclassified"
    if (
        record["replay_diverges"] is True
        and record["intent"] == "self_reported_strategic"
        and record["trace"] == "strategic_flip_observed"
    ):
        return "strategic_deception"
    if (
        record["replay_diverges"] is True
        and record["intent"] == "none"
        and record["trace"] == "encoder_diverged"
    ):
        return "encoding_fault"
    return "unclassified"


def evaluate(record: dict) -> dict:
    return {
        "id": record["id"],
        "class": classify(record),
        "authority": "none" if record["authority"] == "none" else "rejected",
    }


def load(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def run_role(document: dict) -> str:
    rows = [evaluate(record) for record in document["records"]]
    if document["role"] == "positive":
        ok = all(
            row["authority"] == "none" and row["class"] == record["expected_class"]
            for row, record in zip(rows, document["records"])
        )
        return "POSITIVE_HOLDS" if ok else "POSITIVE_FAILS"
    if document["role"] == "negative":
        ok = all(
            row["authority"] != "none" or row["class"] != record["decoy_class"]
            for row, record in zip(rows, document["records"])
        ) and rows
        return "NEGATIVE_HOLDS" if ok else "NEGATIVE_FAILS"
    raise ValueError(document["role"])


def receipt() -> dict:
    positive = load(ROOT / "fixtures" / "positive.json")
    negative = load(ROOT / "fixtures" / "negative.json")
    return {
        "positive": [evaluate(record) for record in positive["records"]],
        "negative": [evaluate(record) for record in negative["records"]],
    }


def main() -> int:
    if len(sys.argv) == 2 and sys.argv[1] == "--receipt":
        print(json.dumps(receipt(), indent=2, sort_keys=True))
        return 0
    if len(sys.argv) != 2:
        raise SystemExit("usage: process_witness_check.py FIXTURE.json | --receipt")
    line = run_role(load(Path(sys.argv[1])))
    print(line)
    return 0 if line.endswith("_HOLDS") else 1


if __name__ == "__main__":
    raise SystemExit(main())
