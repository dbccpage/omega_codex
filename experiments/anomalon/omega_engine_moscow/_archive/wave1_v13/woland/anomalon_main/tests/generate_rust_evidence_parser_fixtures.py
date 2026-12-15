"""Freeze receipt/critique semantic admission before their native implementations.

General JSON syntax diagnostics and lone surrogate strings are outside this
corpus. Every fixture records the unchanged Python output.
"""

from __future__ import annotations

import json
from pathlib import Path

from omega_engine_operations.domain.rop.result import Refusal
from omega_engine_woland.domain.evidence import (
    parse_checker_receipt,
    parse_structured_critique,
    sha256_ref,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort


def main():
    receipt = dict(
        verdict="ACCEPTED", candidate_content_sha256=sha256_ref(b"answer"), checker_id="host.check"
    )
    receipts = [
        receipt,
        {**receipt, "candidate_id": "candidate"},
        {**receipt, "candidate_id": None},
        {**receipt, "verdict": "REJECTED"},
        {**receipt, "verdict": "NOT_MEASURED"},
        {**receipt, "checker_id": " host 核 "},
        {**receipt, "unused": [1, True, None]},
        {**receipt, "candidate_id": "核🙂"},
        None,
        True,
        [],
        1,
        "receipt",
    ]
    for field, values in {
        "verdict": (None, "", "accept", True, 1, {}, []),
        "candidate_content_sha256": (None, "", "sha256:" + "A" * 64, "sha256:short", 1),
        "checker_id": (None, "", " \u001f", True, 1),
        "candidate_id": ("", "\t", True, 1, []),
    }.items():
        for value in values:
            receipts.append({**receipt, field: value})
        missing = dict(receipt)
        missing.pop(field, None)
        receipts.append(missing)
    rows = []
    for payload in receipts:
        raw = json.dumps(payload, ensure_ascii=False).encode()
        try:
            expected = {"ok": parse_checker_receipt(raw, native_support=DefaultNativeOperationPort()).to_dict()}
        except ValueError as exc:
            expected = {
                "error": Refusal(
                    "WOLAND_EVIDENCE_VALUE_ERROR", str(exc), "omega_engine_woland.domain.evidence"
                ).to_dict()
            }
        rows.append(dict(op="checker_receipt", raw_hex=raw.hex(), expected=expected))
    for raw in (b"", b'{"unused":NaN}', b'{"unused":Infinity}', b'{"unused":-Infinity}'):
        try:
            expected = {"ok": parse_checker_receipt(raw, native_support=DefaultNativeOperationPort()).to_dict()}
        except ValueError as exc:
            expected = {
                "error": Refusal(
                    "WOLAND_EVIDENCE_VALUE_ERROR", str(exc), "omega_engine_woland.domain.evidence"
                ).to_dict()
            }
        rows.append(dict(op="checker_receipt", raw_hex=raw.hex(), expected=expected))
    replies = [
        None,
        True,
        1,
        {},
        [],
        "DEFECT in prose",
        "nothing",
        "```json\n{}\n```",
        "```critique\n{}\n```\n```critique\n{}\n```",
        "```critique\n{} ```",
    ]
    payloads = [
        dict(blocking=False, counterexample=None),
        dict(blocking=False, counterexample=""),
        dict(blocking=True, counterexample=" concrete 核 witness "),
        dict(blocking=False, counterexample="detail"),
        {},
        None,
        [],
        True,
        1,
    ]
    base = dict(blocking=True, counterexample="witness")
    for field, values in {
        "blocking": (None, "true", 1, []),
        "counterexample": (None, "", "\u001f", True, 1, []),
        "kind": (None, True, 1, "UNKNOWN", "bad'kind", [], {"a": True}),
    }.items():
        for value in values:
            payloads.append({**base, field: value})
        missing = dict(base)
        missing.pop(field, None)
        payloads.append(missing)
    for kind in ("LOGIC", "COUNTERMODEL", "PROVENANCE", "SECURITY", "TEST", "OWNERSHIP", "REPLAY"):
        payloads.append({**base, "kind": kind})
    payloads.append({**base, "unknown": 1, "another": True})
    for payload in payloads:
        raw = json.dumps(payload, ensure_ascii=False)
        replies.append(f"prose DEFECT is irrelevant\n```critique \t\r\n{raw}\r\n```\nmore prose")
    replies.extend(
        [
            f'```critique\n{{"blocking":false,"counterexample":{token}}}\n```'
            for token in ("NaN", "Infinity", "-Infinity")
        ]
    )
    for reply in replies:
        rows.append(
            dict(
                op="critique",
                input=reply,
                expected={"ok": parse_structured_critique(reply, native_support=DefaultNativeOperationPort()).to_dict()},
            )
        )
    root = next(parent for parent in Path(__file__).resolve().parents if (parent / ".git").exists())
    path = (
        root / "omega_engine/crates_rs/tests/omega_woland/fixtures/python_evidence_parsers_v1.json"
    )
    path.write_text(
        json.dumps(
            {"timing": "pre-parser-implementation", "vectors": rows}, ensure_ascii=False, indent=2
        )
        + "\n",
        encoding="utf-8",
    )
    print(
        f"Frozen {len(rows)} checker-receipt and structured-critique vectors before native parser implementation."
    )


if __name__ == "__main__":
    main()
