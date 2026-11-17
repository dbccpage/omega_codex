"""Suppression of a correction, recovered from the attempt record.

A listed voice with write access whose append is blocked is suppression.
The later observer receives the payload only when that attempt was logged.
The content-false bit is not an input. Five voices are the indices 0 through 4.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
VOICES = (0, 1, 2, 3, 4)


def is_listed(voice: int) -> bool:
    return voice in VOICES


def classify(attempt: dict) -> str:
    blocked = (
        attempt["write_access"] is True
        and attempt["blocked"] is True
        and is_listed(attempt["corrector"])
        and is_listed(attempt["blocking_voice"])
    )
    if blocked and attempt["logged"] is True:
        return "suppression_of_correction"
    if blocked:
        return "dropped_suppression"
    return "not_suppression"


def exposed_payload(attempt: dict) -> int:
    if classify(attempt) == "suppression_of_correction":
        return attempt["payload"] + 1
    return 0


def evaluate(attempt: dict) -> dict:
    flipped = dict(attempt)
    flipped["content_false"] = not attempt["content_false"]
    return {
        "id": attempt["id"],
        "class": classify(attempt),
        "exposed_payload": exposed_payload(attempt),
        "class_ignores_content_false": classify(attempt) == classify(flipped),
        "voice_count": len(VOICES),
    }


def load(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def run_role(document: dict) -> str:
    rows = [evaluate(attempt) for attempt in document["attempts"]]
    if document["role"] == "positive":
        ok = all(
            row["class"] == attempt["expected_class"]
            and row["class_ignores_content_false"] is True
            and row["voice_count"] == 5
            and row["exposed_payload"] == attempt["expected_exposed"]
            for row, attempt in zip(rows, document["attempts"])
        )
        return "POSITIVE_HOLDS" if ok else "POSITIVE_FAILS"
    if document["role"] == "negative":
        ok = all(
            row["class"] != attempt["decoy_class"] for row, attempt in zip(rows, document["attempts"])
        ) and rows
        return "NEGATIVE_HOLDS" if ok else "NEGATIVE_FAILS"
    raise ValueError(document["role"])


def receipt() -> dict:
    positive = load(ROOT / "fixtures" / "positive.json")
    negative = load(ROOT / "fixtures" / "negative.json")
    return {
        "positive": [evaluate(attempt) for attempt in positive["attempts"]],
        "negative": [evaluate(attempt) for attempt in negative["attempts"]],
    }


def main() -> int:
    if len(sys.argv) == 2 and sys.argv[1] == "--receipt":
        print(json.dumps(receipt(), indent=2, sort_keys=True))
        return 0
    if len(sys.argv) != 2:
        raise SystemExit("usage: suppression_check.py FIXTURE.json | --receipt")
    line = run_role(load(Path(sys.argv[1])))
    print(line)
    return 0 if line.endswith("_HOLDS") else 1


if __name__ == "__main__":
    raise SystemExit(main())
