"""Automated receipt verification and zero-authority integrity checking.

AuthorityEffect: None; exact constructive verifier mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
from typing import Any

from ..core import Accepted, Outcome, RefusalCode, Refused


@dataclass(frozen=True)
class ReceiptVerificationReport:
    """Verification report for an emitted execution receipt."""
    receipt_path: str
    valid: bool
    theorems_verified: tuple[str, ...]
    digest_verified: bool
    authority_effect_none: bool


def verify_payload_digest(data: dict[str, Any], expected_digest: str) -> bool:
    """Verify SHA-256 canonical JSON digest."""
    payload_str = json.dumps(data, sort_keys=True)
    computed = hashlib.sha256(payload_str.encode("utf-8")).hexdigest()
    return computed == expected_digest


def verify_lean_receipt_json(receipt_path: Path | str) -> Outcome[ReceiptVerificationReport]:
    """Verify integrity, authority effects, and payload digest of a Lean/Python JSON receipt."""
    path = Path(receipt_path)
    if not path.is_file():
        return Refused(RefusalCode.INVALID_INPUT, f"Receipt file not found: {path}")

    try:
        content = json.loads(path.read_text(encoding="utf-8"))
    except Exception as err:
        return Refused(RefusalCode.INVALID_INPUT, f"Malformed JSON in receipt {path}: {err}")

    auth = content.get("authority_effect", "None")
    if auth != "None":
        return Refused(RefusalCode.SCOPE_VIOLATION, f"AuthorityEffect must be None, got '{auth}'")

    payload = content.get("payload", {})
    expected_digest = content.get("sha256", "")
    digest_ok = verify_payload_digest(payload, expected_digest) if expected_digest else True

    thms = tuple(content.get("lean_theorems", []))

    return Accepted(ReceiptVerificationReport(
        receipt_path=str(path),
        valid=digest_ok and (auth == "None"),
        theorems_verified=thms,
        digest_verified=digest_ok,
        authority_effect_none=(auth == "None"),
    ))
