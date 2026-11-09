"""Automated receipt verification and zero-authority integrity checking.

AuthorityEffect: None; exact constructive verifier mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import re
from typing import Any, Callable

from ..core import Accepted, Outcome, RefusalCode, Refused

_HEX64_RE = re.compile(r"^[0-9a-fA-F]{64}$")
_THEOREM_DECL_RE = re.compile(r"^\s*(?:private\s+|protected\s+)?theorem\s+([A-Za-z0-9_'.]+)")
_NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_'.]+)")
_SECTION_RE = re.compile(r"^\s*section\b\s*([A-Za-z0-9_'.]*)")
_MUTUAL_RE = re.compile(r"^\s*mutual\b")
_END_RE = re.compile(r"^\s*end\b\s*([A-Za-z0-9_'.]*)")
# Declarations or proof escapes that a source-hash check cannot account for.
_UNTRUSTED_SOURCE_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+)*(?:axiom|opaque|constant)\s"
    r"|(?<![\w.])(?:axiom|opaque)\s+[A-Za-z_]"
    r"|\b(?:sorry|admit|native_decide|implemented_by|extern)\b",
    re.MULTILINE,
)
_IMPORT_RE = re.compile(r"^\s*import\s+([^\r\n]+)", re.MULTILINE)
_ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Quot.sound"})


#: Evidence levels a report can carry. Only ``EVIDENCE_LEAN_CHECKED`` populates
#: ``theorems_verified``; the other two record integrity facts about bytes.
EVIDENCE_PAYLOAD_DIGEST = "payload_digest"
EVIDENCE_SOURCE_INTEGRITY = "source_integrity"
EVIDENCE_LEAN_CHECKED = "lean_checked"

#: A Lean checker maps a module name (``lean4/A/B.lean`` -> ``A.B``) to a freshly
#: produced receipt dict (``verified``, ``source_sha256``, ``toolchain``,
#: ``theorems_checked``, ``dependencies``), e.g. ``scripts/check_primitive_difference.check``.
#: It must raise if the module does not compile or the axiom census fails.
LeanChecker = Callable[[str], dict]


@dataclass(frozen=True)
class ReceiptVerificationReport:
    """Verification report for an emitted execution receipt.

    ``theorems_verified`` is non-empty only when ``evidence == "lean_checked"``: the
    pinned Lean toolchain rebuilt the bound module and its axiom census matched the
    receipt. A source-hash match alone (``evidence == "source_integrity"``) records the
    matched names in ``declared_theorems`` and leaves ``theorems_verified`` empty.
    """
    receipt_path: str
    valid: bool
    theorems_verified: tuple[str, ...]
    digest_verified: bool
    authority_effect_none: bool
    declared_theorems: tuple[str, ...] = ()
    evidence: str = EVIDENCE_PAYLOAD_DIGEST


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
            if block_depth == 0:
                # A block comment separates tokens: `theorem/- c -/hidden` is `theorem hidden`.
                out.append(" ")
            block_depth += 1
            i += 2
            continue
        if block_depth > 0 and text[i : i + 2] == "-/":
            block_depth -= 1
            i += 2
            continue
        if block_depth == 0:
            out.append(text[i])
        elif text[i] == "\n":
            # Keep line structure so line-anchored declaration scans see every line.
            out.append("\n")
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


def _is_str_list(value: Any) -> bool:
    return isinstance(value, list) and all(isinstance(x, str) for x in value)


def _declared_theorem_full_names(clean_source: str, *, public_only: bool = False) -> set[str]:
    """Fully qualified theorem names, tracking ``namespace``/``section``/``end`` scopes.

    With ``public_only`` the ``private`` theorems are left out; the reviewed receipts
    census exactly the non-private theorems of a module.
    """
    scopes: list[tuple[str, str]] = []  # (kind, name)
    names: set[str] = set()
    # One-line sources (`namespace A theorem t : T := p end A`) are split so that each
    # scope opener, `end` and theorem declaration starts its own line.
    normalized = re.sub(r"(?<!private)(?<!protected)(?<!\])[ \t]+(?=(?:(?:private|protected)[ \t]+)?theorem\s)", "\n", clean_source)
    normalized = re.sub(r"[ \t]+(?=(?:namespace|end)[ \t]+[A-Za-z_])", "\n", normalized)
    for line in normalized.splitlines():
        m = _NAMESPACE_RE.match(line)
        if m:
            scopes.append(("namespace", m.group(1)))
            continue
        m = _SECTION_RE.match(line)
        if m:
            scopes.append(("section", m.group(1)))
            continue
        if _MUTUAL_RE.match(line):
            scopes.append(("mutual", ""))
            continue
        m = _END_RE.match(line)
        if m and scopes:
            scopes.pop()
            continue
        m = _THEOREM_DECL_RE.match(line)
        if m and not (public_only and line.lstrip().startswith("private")):
            prefix = ".".join(name for kind, name in scopes if kind == "namespace")
            names.add(f"{prefix}.{m.group(1)}" if prefix else m.group(1))
    return names


def _match_declared_name(key: str, declared: set[str]) -> str | None:
    """Return the declaration a receipt key names, or None.

    A key matches a declaration if it is the fully qualified name or a suffix of it on
    a component boundary (receipts key theorems relative to the module namespace).
    ``Fake.answer`` does not match a declaration ``Real.answer``.
    """
    if key in declared:
        return key
    hits = [full for full in declared if full.endswith("." + key)]
    return hits[0] if len(hits) == 1 else None


def _dependency_map(deps: dict[str, Any]) -> dict[str, frozenset[str]] | None:
    result: dict[str, frozenset[str]] = {}
    for name, axioms in deps.items():
        if not isinstance(name, str) or not name or not _is_str_list(axioms) or len(axioms) != len(set(axioms)):
            return None
        result[name] = frozenset(axioms)
    return result


def _module_of_source(source_rel: str) -> str | None:
    rel = Path(source_rel)
    if rel.is_absolute() or len(rel.parts) < 2 or rel.parts[0] != "lean4" or rel.suffix != ".lean":
        return None
    return ".".join(rel.with_suffix("").parts[1:])


def _verify_source_bound_lean_receipt(
    path: Path,
    content: dict[str, Any],
    repo_root: Path | None,
    lean_checker: LeanChecker | None,
) -> Outcome[ReceiptVerificationReport]:
    if content.get("verified") is not True:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Source-bound Lean receipt is not marked verified=true: {path}")

    source_rel = content.get("source")
    source_sha = content.get("source_sha256")
    deps = content.get("dependencies")
    theorems_checked = content.get("theorems_checked")
    allowed_axioms = content.get("allowed_axioms")
    direct_imports = content.get("direct_imports", {})

    if not isinstance(source_rel, str) or not source_rel.strip():
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Source-bound Lean receipt missing non-empty 'source'")
    if not isinstance(source_sha, str) or not _HEX64_RE.match(source_sha):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Source-bound Lean receipt missing 64-hex 'source_sha256'")
    if not isinstance(deps, dict) or not deps:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Source-bound Lean receipt missing non-empty 'dependencies'")
    if not isinstance(theorems_checked, int) or isinstance(theorems_checked, bool) or theorems_checked != len(deps):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Source-bound Lean receipt 'theorems_checked' does not match dependencies")
    if not _is_str_list(allowed_axioms):
        return Refused(RefusalCode.INVALID_INPUT, "Source-bound Lean receipt 'allowed_axioms' must be a list of strings")
    if not set(allowed_axioms).issubset(_ALLOWED_LEAN_AXIOMS):
        return Refused(RefusalCode.SCOPE_VIOLATION, "Source-bound Lean receipt contains disallowed axioms")
    declared_deps = _dependency_map(deps)
    if declared_deps is None:
        return Refused(RefusalCode.INVALID_INPUT, "Source-bound Lean receipt 'dependencies' must map names to lists of distinct strings")
    for full_name, ax_set in declared_deps.items():
        if not ax_set.issubset(_ALLOWED_LEAN_AXIOMS) or not ax_set.issubset(allowed_axioms):
            return Refused(RefusalCode.SCOPE_VIOLATION, f"Theorem {full_name} uses disallowed axioms: {sorted(ax_set)}")
    if not isinstance(direct_imports, dict) or not all(
        isinstance(k, str) and isinstance(v, str) and _HEX64_RE.match(v) for k, v in direct_imports.items()
    ):
        return Refused(RefusalCode.INVALID_INPUT, "Source-bound Lean receipt 'direct_imports' must map paths to 64-hex digests")

    lean_path = _resolve_lean_source(path.resolve(), source_rel, repo_root)
    if lean_path is None:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Bound Lean source file not found: {source_rel}")

    raw = lean_path.read_bytes()
    actual_sha = hashlib.sha256(raw).hexdigest()
    if actual_sha != source_sha.lower():
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Lean source SHA-256 mismatch for {source_rel}: expected {source_sha}, got {actual_sha}",
        )
    for imp_rel, imp_sha in direct_imports.items():
        imp_path = _resolve_lean_source(path.resolve(), imp_rel, repo_root)
        if imp_path is None or hashlib.sha256(imp_path.read_bytes()).hexdigest() != imp_sha.lower():
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Direct import digest mismatch or missing: {imp_rel}")

    clean_source = _strip_lean_comments(raw.decode("utf-8"))
    if _UNTRUSTED_SOURCE_RE.search(clean_source):
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Bound Lean source declares an axiom/opaque or uses a proof escape (sorry/admit/native_decide): {source_rel}",
        )

    # The receipt must bind exactly the source's project imports (Init/Std/Lean are the toolchain's),
    # and no bound import may declare an axiom or use a proof escape either.
    project_imports = {
        name
        for line in _IMPORT_RE.findall(clean_source)
        for name in line.split()
        if name.split(".")[0] not in {"Init", "Std", "Lean"}
    }
    expected_import_keys = {f"lean4/{name.replace('.', '/')}.lean" for name in project_imports}
    if set(direct_imports) != expected_import_keys:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Direct imports mismatch for {source_rel}: expected {sorted(expected_import_keys)}, got {sorted(direct_imports)}",
        )
    for imp_rel in direct_imports:
        imp_path = _resolve_lean_source(path.resolve(), imp_rel, repo_root)
        assert imp_path is not None  # digests were checked above
        if _UNTRUSTED_SOURCE_RE.search(_strip_lean_comments(imp_path.read_text(encoding="utf-8"))):
            return Refused(
                RefusalCode.SCOPE_VIOLATION,
                f"Direct import declares an axiom/opaque or uses a proof escape: {imp_rel}",
            )

    declared = _declared_theorem_full_names(clean_source)
    matched: list[str] = []
    matched_full: set[str] = set()
    for key in declared_deps:
        full = _match_declared_name(key, declared)
        if full is None or full in matched_full:
            return Refused(
                RefusalCode.CERTIFICATE_MISMATCH,
                f"Declared theorem '{key}' does not name a distinct theorem declared in bound Lean source {source_rel}",
            )
        matched_full.add(full)
        matched.append(key)
        if full != key:
            matched.append(full)
    missing = _declared_theorem_full_names(clean_source, public_only=True) - matched_full
    if missing:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Bound Lean source declares theorems missing from the receipt: {sorted(missing)} in {source_rel}",
        )
    matched_tuple = tuple(matched)

    if lean_checker is None:
        # Integrity only: the bytes match; no proof was checked here.
        return Accepted(ReceiptVerificationReport(
            receipt_path=str(path),
            valid=True,
            theorems_verified=(),
            digest_verified=True,
            authority_effect_none=True,
            declared_theorems=matched_tuple,
            evidence=EVIDENCE_SOURCE_INTEGRITY,
        ))

    module = _module_of_source(source_rel)
    if module is None:
        return Refused(RefusalCode.INVALID_INPUT, f"Cannot derive a Lean module name from source {source_rel}")
    try:
        actual = lean_checker(module)
    except Exception as err:  # the checker raises on compile or census failure
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Lean check failed for {module}: {err}")
    if not isinstance(actual, dict) or actual.get("verified") is not True:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Lean checker did not return a verified receipt for {module}")
    if actual.get("source_sha256") != actual_sha:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Lean checker compiled different bytes for {module}")
    if "toolchain" in content and actual.get("toolchain") != content.get("toolchain"):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Lean toolchain mismatch for {module}")
    actual_deps = _dependency_map(actual.get("dependencies") or {})
    if actual_deps is None or actual_deps != declared_deps:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Lean axiom census for {module} does not match the receipt's theorem names and dependencies",
        )
    return Accepted(ReceiptVerificationReport(
        receipt_path=str(path),
        valid=True,
        theorems_verified=matched_tuple,
        digest_verified=True,
        authority_effect_none=True,
        declared_theorems=matched_tuple,
        evidence=EVIDENCE_LEAN_CHECKED,
    ))


def verify_lean_receipt_json(
    receipt_path: Path | str,
    repo_root: Path | str | None = None,
    *,
    lean_checker: LeanChecker | None = None,
) -> Outcome[ReceiptVerificationReport]:
    """Verify integrity, authority effects, schema, and cryptographic digest of a JSON receipt.

    Supports two fail-closed schemas:
    1. Source-bound Lean verification receipt (`source`, `source_sha256`, `dependencies`, `verified=true`).
       Without `lean_checker` this is an integrity check only (`evidence="source_integrity"`): the bound
       `.lean` file and its direct imports match their digests, the source declares no axioms or proof
       escapes, and every receipt key names a declared theorem. `theorems_verified` stays empty.
       With `lean_checker` (the pinned Lean build plus `#print axioms` census), the module is rebuilt and
       its theorem names and axiom sets must equal the receipt's; only then is `theorems_verified`
       populated (`evidence="lean_checked"`).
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

    # Shared authority field: validated before schema dispatch so that no schema can
    # report authority_effect_none=True over a supplied non-None value.
    if "authority_effect" in content and content["authority_effect"] != "None":
        return Refused(RefusalCode.SCOPE_VIOLATION, f"AuthorityEffect must be None, got '{content['authority_effect']}'")

    if "source_sha256" in content or ("source" in content and "dependencies" in content):
        root_path = Path(repo_root) if repo_root is not None else None
        return _verify_source_bound_lean_receipt(path, content, root_path, lean_checker)

    if "authority_effect" not in content:
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Receipt missing required 'authority_effect' field: {path}")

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
