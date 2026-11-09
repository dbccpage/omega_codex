"""Lean 4 JSON verification receipt replay and cross-language parity validator.

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any, Dict, List, Set

from po.core import Accepted, Outcome, RefusalCode, Refused

FORBIDDEN_AXIOMS = {"Classical.choice", "sorryAx"}


def verify_lean_receipt_file(
    receipt_path: Path,
    repo_root: Path,
    *,
    require_olean: bool = False,
) -> Outcome[Dict[str, Any]]:
    """Verify that a Lean 4 verification receipt is valid and matches current source.

    If require_olean is True, additionally verifies that the compiled object file (.olean)
    exists in .lake/build/ and is at least as new as the source file.
    """
    if not receipt_path.is_file():
        return Refused(code=RefusalCode.INVALID_INPUT, message=f"Missing receipt file: {receipt_path}")

    try:
        data = json.loads(receipt_path.read_text(encoding="utf-8"))
    except Exception as exc:
        return Refused(code=RefusalCode.INVALID_INPUT, message=f"Malformed receipt JSON: {exc}")

    if not data.get("verified"):
        return Refused(code=RefusalCode.CERTIFICATE_MISMATCH, message="Receipt not marked verified: true")

    src_rel = data.get("source")
    if not src_rel:
        return Refused(code=RefusalCode.INVALID_INPUT, message="Receipt missing 'source' field")

    src_path = repo_root / src_rel
    if not src_path.is_file():
        return Refused(code=RefusalCode.INVALID_INPUT, message=f"Referenced source file missing: {src_rel}")

    actual_sha = hashlib.sha256(src_path.read_bytes()).hexdigest()
    if data.get("source_sha256") != actual_sha:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message=f"Source SHA-256 mismatch: {data.get('source_sha256')} != {actual_sha}",
        )

    # Optional .olean compiled artifact verification
    if require_olean:
        src_p = Path(src_rel)
        rel_under_lean = src_p.relative_to("lean4") if src_p.parts and src_p.parts[0] == "lean4" else src_p
        cand1 = repo_root / ".lake" / "build" / "lib" / "lean" / rel_under_lean.with_suffix(".olean")
        cand2 = repo_root / ".lake" / "build" / "lib" / rel_under_lean.with_suffix(".olean")
        olean_path = cand1 if cand1.is_file() else cand2

        if not olean_path.is_file():
            return Refused(
                code=RefusalCode.CERTIFICATE_MISMATCH,
                message=f"Compiled Lean artifact (.olean) missing for {src_rel}: expected at {cand1.relative_to(repo_root)}",
            )
        if olean_path.stat().st_mtime < src_path.stat().st_mtime:
            return Refused(
                code=RefusalCode.CERTIFICATE_MISMATCH,
                message=f"Compiled Lean artifact (.olean) is stale: older than source {src_rel}",
            )

    allowed = set(data.get("allowed_axioms", []))
    if allowed & FORBIDDEN_AXIOMS:
        return Refused(
            code=RefusalCode.SCOPE_VIOLATION,
            message=f"Receipt allows forbidden axioms: {sorted(allowed & FORBIDDEN_AXIOMS)}",
        )

    deps = data.get("dependencies", {})
    for thm, axioms in deps.items():
        thm_ax = set(axioms)
        if thm_ax & FORBIDDEN_AXIOMS:
            return Refused(
                code=RefusalCode.SCOPE_VIOLATION,
                message=f"Theorem {thm} uses forbidden axioms: {sorted(thm_ax & FORBIDDEN_AXIOMS)}",
            )
        if not thm_ax.issubset(allowed):
            return Refused(
                code=RefusalCode.SCOPE_VIOLATION,
                message=f"Theorem {thm} uses axioms outside allowed set: {sorted(thm_ax - allowed)}",
            )

    return Accepted(data)
