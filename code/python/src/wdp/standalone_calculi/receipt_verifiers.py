"""Automated receipt verification and zero-authority integrity checking.

AuthorityEffect: None; exact constructive verifier mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
from typing import Any

from ..core import Accepted, Outcome, RefusalCode, Refused

_HEX64_RE = re.compile(r"^[0-9a-fA-F]{64}$")
_THEOREM_DECL_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?theorem\s+([A-Za-z0-9_']+)\b", re.MULTILINE)
_ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Quot.sound"})


@dataclass(frozen=True)
class ReceiptVerificationReport:
    """Verification report for an emitted execution receipt."""
    receipt_path: str
    valid: bool
    theorems_verified: tuple[str, ...]
    digest_verified: bool
    authority_effect_none: bool
    declared_theorems: tuple[str, ...] = ()


def _strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    while i < n:
        if block_depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text[i : i + 2] == "/-":
            block_depth += 1
            i += 2
            continue
        if block_depth > 0 and text[i : i + 2] == "-/":
            block_depth -= 1
            i += 2
            continue
        if block_depth == 0:
            out.append(text[i])
        i += 1
    return "".join(out)


def verify_payload_digest(data: dict[str, Any], expected_digest: str) -> bool:
    """Verify SHA-256 canonical JSON digest."""
    if not isinstance(data, dict) or not data:
        return False
    if not isinstance(expected_digest, str) or not _HEX64_RE.match(expected_digest):
        return False
    payload_str = json.dumps(data, sort_keys=True)
    computed = hashlib.sha256(payload_str.encode("utf-8")).hexdigest()
    return computed == expected_digest.lower()


def _resolve_lean_source(receipt_path: Path, source_rel: str, repo_root: Path | None) -> Path | None:
    rel = Path(source_rel)
    candidates: list[Path] = []
    if repo_root is not None:
        candidates.append(Path(repo_root) / rel)
    if rel.is_absolute():
        candidates.append(rel)
    for parent in [receipt_path.parent, *receipt_path.parents]:
        candidates.append(parent / rel)
    for cand in candidates:
        if cand.is_file():
            return cand
    return None


def _verify_source_bound_lean_receipt(
    path: Path,
    content: dict[str, Any],
    repo_root: Path | None,
) -> Outcome[ReceiptVerificationReport]:
    if content.get("verified") is not True:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Source-bound Lean receipt is not marked verified=true: {path}")

    source_rel = content.get("source")
    source_sha = content.get("source_sha256")
    deps = content.get("dependencies")
    theorems_checked = content.get("theorems_checked")
    allowed_axioms = content.get("allowed_axioms")

    if not isinstance(source_rel, str) or not source_rel.strip():
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Source-bound Lean receipt missing non-empty 'source'")
    if not isinstance(source_sha, str) or not _HEX64_RE.match(source_sha):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Source-bound Lean receipt missing 64-hex 'source_sha256'")
    if not isinstance(deps, dict) or not deps:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Source-bound Lean receipt missing non-empty 'dependencies'")
    if not isinstance(theorems_checked, int) or isinstance(theorems_checked, bool) or theorems_checked != len(deps):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Source-bound Lean receipt 'theorems_checked' does not match dependencies")
    if not isinstance(allowed_axioms, list) or not set(allowed_axioms).issubset(_ALLOWED_LEAN_AXIOMS):
        return Refused(RefusalCode.SCOPE_VIOLATION, "Source-bound Lean receipt contains disallowed axioms")

    lean_path = _resolve_lean_source(path.resolve(), source_rel, repo_root)
    if lean_path is None:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Bound Lean source file not found: {source_rel}")

    actual_sha = hashlib.sha256(lean_path.read_bytes()).hexdigest()
    if actual_sha != source_sha.lower():
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Lean source SHA-256 mismatch for {source_rel}: expected {source_sha}, got {actual_sha}",
        )

    clean_source = _strip_lean_comments(lean_path.read_text(encoding="utf-8"))
    if re.search(r"\bsorry\b", clean_source):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Bound Lean source contains 'sorry': {source_rel}")

    found_theorems = set(_THEOREM_DECL_RE.findall(clean_source))
    ns_match = re.search(r"^\s*namespace\s+([A-Za-z0-9_.]+)", clean_source, re.MULTILINE)
    ns_prefix = (ns_match.group(1).strip() + ".") if ns_match else ""
    verified_names: list[str] = []
    for full_name, ax_list in deps.items():
        if not isinstance(full_name, str) or not full_name:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Invalid theorem key in receipt dependencies")
        if not isinstance(ax_list, list) or not set(ax_list).issubset(_ALLOWED_LEAN_AXIOMS):
            return Refused(RefusalCode.SCOPE_VIOLATION, f"Theorem {full_name} uses disallowed axioms: {ax_list}")
        short_name = full_name.rsplit(".", 1)[-1]
        if short_name not in found_theorems:
            return Refused(
                RefusalCode.CERTIFICATE_MISMATCH,
                f"Declared theorem '{full_name}' not found in bound Lean source {source_rel}",
            )
        verified_names.append(full_name)
        if ns_prefix and not full_name.startswith(ns_prefix):
            verified_names.append(ns_prefix + short_name)

    verified_tuple = tuple(verified_names)
    return Accepted(ReceiptVerificationReport(
        receipt_path=str(path),
        valid=True,
        theorems_verified=verified_tuple,
        digest_verified=True,
        authority_effect_none=True,
        declared_theorems=verified_tuple,
    ))


def verify_lean_receipt_json(
    receipt_path: Path | str,
    repo_root: Path | str | None = None,
) -> Outcome[ReceiptVerificationReport]:
    """Verify integrity, authority effects, schema, and cryptographic digest of a JSON receipt.

    Supports two fail-closed schemas:
    1. Source-bound Lean verification receipt (`source`, `source_sha256`, `dependencies`, `verified=true`),
       verifying the bound `.lean` file's SHA-256 digest and theorem declarations before populating
       `theorems_verified`.
    2. Signed execution payload receipt (`authority_effect == "None"`, non-empty `payload` dict, and valid
       64-hex `sha256` digest). Any unverified theorem names in `lean_theorems` are recorded only in
       `declared_theorems`, keeping `theorems_verified` empty unless source-verified.
    """
    path = Path(receipt_path)
    if not path.is_file():
        return Refused(RefusalCode.INVALID_INPUT, f"Receipt file not found: {path}")

    try:
        content = json.loads(path.read_text(encoding="utf-8"))
    except Exception as err:
        return Refused(RefusalCode.INVALID_INPUT, f"Malformed JSON in receipt {path}: {err}")

    if not isinstance(content, dict) or not content:
        return Refused(RefusalCode.INVALID_INPUT, f"Receipt JSON must be a non-empty object: {path}")

    if "source_sha256" in content or ("source" in content and "dependencies" in content):
        root_path = Path(repo_root) if repo_root is not None else None
        return _verify_source_bound_lean_receipt(path, content, root_path)

    if "authority_effect" not in content:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Receipt missing required 'authority_effect' field: {path}")

    auth = content.get("authority_effect")
    if auth != "None":
        return Refused(RefusalCode.SCOPE_VIOLATION, f"AuthorityEffect must be None, got '{auth}'")

    payload = content.get("payload")
    if not isinstance(payload, dict) or not payload:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Receipt missing required non-empty 'payload' object: {path}")

    expected_digest = content.get("sha256")
    if not isinstance(expected_digest, str) or not _HEX64_RE.match(expected_digest):
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Receipt missing required 64-character hex 'sha256' digest: {path}",
        )

    if not verify_payload_digest(payload, expected_digest):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Receipt payload SHA-256 digest mismatch: {path}")

    raw_declared = content.get("lean_theorems", [])
    if not isinstance(raw_declared, list) or not all(isinstance(x, str) for x in raw_declared):
        return Refused(RefusalCode.INVALID_INPUT, "Field 'lean_theorems' must be a list of strings")

    return Accepted(ReceiptVerificationReport(
        receipt_path=str(path),
        valid=True,
        theorems_verified=(),
        digest_verified=True,
        authority_effect_none=True,
        declared_theorems=tuple(raw_declared),
    ))
