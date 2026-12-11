"""Freeze source-order JSON framing and novella bytes before the native renderer."""

from __future__ import annotations

import datetime
import hashlib
import json
import random
import struct
from pathlib import Path
from unittest.mock import patch

from omega_engine_woland.render import render_novella as source


def main() -> None:
    root = next(p for p in Path(__file__).resolve().parents if (p / ".git").exists())
    timestamp = "2026-10-05 01:02:03 UTC"

    class FrozenDatetime(datetime.datetime):
        @classmethod
        def now(cls, tz: datetime.tzinfo | None = None) -> datetime.datetime:
            return cls(2026, 10, 5, 1, 2, 3, tzinfo=tz)

    literal_cases = []
    for text in [
        "",
        "plain",
        "\n",
        "a\r\nb\t\x00",
        "é e\u0301 😀",
        "`",
        "``",
        "```",
        "````json\nx\n````",
        "` `` ``` ```` `````",
        "# heading\n\n## injected",
        "\x7f\u0085\u2028\u2029",
    ]:
        for language in ["", "json", "rust"]:
            literal_cases.append(
                {
                    "text": text,
                    "language": language,
                    "output": source._literal_block(text, language),
                }
            )
    record_cases = []
    raw_cases = [
        "null",
        "true",
        "false",
        '"control\\n\\r\\t\\b\\f\\u0000\\u001f"',
        '"é é 😀 \\u007f\\u0085\\u2028\\u2029"',
        "[]",
        "{}",
        '{"z":1,"a":2,"middle":{"y":[],"b":{}},"list":[null,true,{"q":1,"a":0}]}',
        '{"same":1,"later":2,"same":3}',
        '{"$serde_json::private::Number":"2"}',
        "-0",
        "-0.0",
        "1e999",
        "-1e999",
        "1e-999",
        "-1e-999",
        str(2**512),
        str(-(2**512)),
    ]
    raw_cases.extend(
        repr(n)
        for n in [
            1.0,
            -1.0,
            1e-7,
            1e-6,
            1e-5,
            1e-4,
            1e15,
            1e16,
            1e22,
            1e23,
            5e-324,
            2.2250738585072014e-308,
            1.7976931348623157e308,
        ]
    )
    rng = random.Random(480)
    while len(raw_cases) < 600:
        value = struct.unpack("!d", rng.getrandbits(64).to_bytes(8, "big"))[0]
        if value == value and abs(value) != float("inf"):
            raw_cases.append(repr(value))
    for raw in raw_cases:
        record_cases.append({"input_json": raw, "output": source._record(json.loads(raw))})

    report = {
        "status": "UNAVAILABLE",
        "source": "DETERMINISTIC_SYNTHETIC_DIAGNOSTIC",
        "dimension": 28,
        "reason": "source fixture",
    }
    base = {
        "run_key": "run-e\u0301",
        "objective": "Exact captured bytes: ```\n😀\n```",
        "now_utc": timestamp,
        "prompt_sbe": report,
        "sieve_sbe": report,
    }
    variants = [
        {},
        {"now_utc": ""},
        {"prompt_metrics": {}},
        {"prompt_metrics": {"z": 1, "a": 2, "nested": {"b": 0, "a": 1}}},
        {"antibodies_loaded": [{"status": "proposed", "id": "d1", "authority_effect": "None"}]},
        {
            "candidates_data": [
                {
                    "z": 1,
                    "content": "````\n# hostile\n````",
                    "a": "e\u0301",
                    "provenance": {
                        "usage": {"total_tokens": 3, "prompt_tokens": 1},
                        "parameters": {"temperature": 0.0, "max_tokens": 2},
                    },
                },
                {"id": "second"},
            ]
        },
        {"compilation_gate": [{"status": "NOT_RUN", "reason": "missing native checker"}]},
        {
            "critiques_data": [
                {
                    "seat_id": "seat_koroviev",
                    "body": "raw\n`````\nline",
                    "candidate_id": "c1",
                    "challenge": {"z": False, "a": None},
                },
                {"body": "", "status": "MALFORMED"},
            ]
        },
        {"woland_sieve_text": "raw\n` ```\nbyte capture"},
        {
            "margarita_checks": [{"seat": "margarita", "disposition": "UNATTESTED"}],
            "margarita_overall": "not verified",
        },
        {"master_assessment": {"z": None, "a": []}, "verdict": "PROPOSED_FOR_EXTERNAL_ADMISSION"},
        {
            "intern_checks": ["CAPTURED", "NOT_VERIFIED"],
            "mined_antibodies": [{"z": "proposed", "a": "None"}],
        },
        {"abadonna_guidance": {}, "consecration": "COMPOSTED_WITH_REENTRY_GUIDANCE"},
        {"abadonna_guidance": {"next": "re-entry", "prior": [1, 2]}, "consecration": "PROPOSED"},
    ]
    optional_lists = [
        "antibodies_loaded",
        "candidates_data",
        "compilation_gate",
        "critiques_data",
        "margarita_checks",
        "intern_checks",
        "mined_antibodies",
    ]
    variants.extend({field: value} for field in optional_lists for value in [None, []])
    for fence in ["", "`", "```", "``````", "e\u0301😀\u2028\u2029\x00"]:
        variants.append(
            {
                "objective": fence,
                "run_key": fence,
                "candidates_data": [{"content": fence, "a": 1, "z": 2}],
                "critiques_data": [{"body": fence, "z": 2, "a": 1}],
            }
        )
    complete = {}
    for item in variants[:14]:
        complete.update(item)
    variants.append(complete)
    novella_cases = []
    with patch.object(source.datetime, "datetime", FrozenDatetime):
        for variant in variants:
            arguments = {**base, **variant}
            output = source.render_7act_novella(**arguments)
            novella_cases.append(
                {
                    "input_json": json.dumps(arguments, ensure_ascii=False, separators=(",", ":")),
                    "timestamp": timestamp,
                    "output": output,
                    "sha256": hashlib.sha256(output.encode()).hexdigest(),
                }
            )
        for objective, candidates in [
            ("", []),
            ("prompt 😀", [{"content": "exact e\u0301"}]),
            ("```\ncontext", [{"id": "empty"}]),
        ]:
            arguments = {
                "run_key": "default-sbe",
                "objective": objective,
                "candidates_data": candidates,
            }
            output = source.render_7act_novella(**arguments)
            novella_cases.append(
                {
                    "input_json": json.dumps(arguments, ensure_ascii=False, separators=(",", ":")),
                    "timestamp": timestamp,
                    "output": output,
                    "sha256": hashlib.sha256(output.encode()).hexdigest(),
                }
            )
    payload = {
        "schema": "omega.woland.python-novella.v1",
        "freeze": "before-native-implementation",
        "literal": literal_cases,
        "record": record_cases,
        "novella": novella_cases,
    }
    path = root / "omega_engine/crates_rs/tests/omega_woland/fixtures/python_novella_v1.json"
    path.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(
        f"Frozen {len(literal_cases)} literal, {len(record_cases)} record, {len(novella_cases)} novella cases; sha256={hashlib.sha256(path.read_bytes()).hexdigest()}"
    )


if __name__ == "__main__":
    main()
