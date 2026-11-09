"""Automated receipt verification and zero-authority integrity checking.

AuthorityEffect: None; exact constructive verifier mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
import functools
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from typing import Any

from ..core import Accepted, Outcome, RefusalCode, Refused

_HEX64_RE = re.compile(r"^[0-9a-fA-F]{64}$")
_ALLOWED_LEAN_AXIOMS = frozenset({"propext", "Quot.sound"})
_FORBIDDEN_LEAN_SOURCE_RE = re.compile(
    r"^\s*(?:axiom|opaque)\s|\b(?:axiom|opaque|sorry|admit|native_decide|Classical\.choice)\b",
    re.MULTILINE,
)
_CANONICAL_REPO_ROOT = Path(__file__).resolve().parents[5]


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
            if block_depth == 0:
                out.append(" ")
            i += 2
            continue
        if block_depth == 0:
            out.append(text[i])
        elif text[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def _extract_theorem_pairs(clean_source: str, default_prefix: str = "") -> list[tuple[str, str]]:
    """Extract (short_name, full_name) theorem pairs tracking nested namespaces."""
    normalized = re.sub(r"\b(namespace\s+[A-Za-z0-9_.]+)\s+", r"\1\n", clean_source)
    normalized = re.sub(r"\s+\b(end\s+[A-Za-z0-9_.]+)\b", r"\n\1", normalized)
    normalized = re.sub(r"(?<![@\w\]])\s+\b(theorem\s+[A-Za-z0-9_.']+)\b", r"\n\1", normalized)

    ns_stack: list[str] = []
    out: list[tuple[str, str]] = []
    for line in normalized.splitlines():
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.]+)", line)
        if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
            ns_stack.pop()
            continue
        m_thm = re.match(r"^\s*theorem\s+([A-Za-z0-9_.']+)", line)
        if m_thm:
            name = m_thm.group(1)
            full = ".".join(ns_stack + [name]) if ns_stack else (default_prefix + name)
            out.append((name, full))
    return out


@functools.lru_cache(maxsize=1)
def _load_canonical_receipt_map() -> dict[str, Path]:
    """Load source_rel -> canonical receipt path mapping from scripts/check_primitive_difference.py."""
    cpd_path = _CANONICAL_REPO_ROOT / "scripts" / "check_primitive_difference.py"
    if not cpd_path.is_file():
        return {}
    try:
        ns: dict[str, Any] = {"__file__": str(cpd_path)}
        exec(compile(cpd_path.read_text(encoding="utf-8"), str(cpd_path), "exec"), ns)
        receipts = ns.get("RECEIPTS", {})
        if not isinstance(receipts, dict):
            return {}
        mapping: dict[str, Path] = {}
        for mod, rel_path in receipts.items():
            source_rel = "lean4/" + str(mod).replace(".", "/") + ".lean"
            mapping[source_rel] = (_CANONICAL_REPO_ROOT / str(rel_path)).resolve()
        return mapping
    except Exception:
        return {}


def _is_canonical_reviewed_receipt(
    lean_path: Path,
    source_rel: str,
    actual_sha: str,
    content: dict[str, Any],
) -> bool:
    """Check if content matches a reviewed canonical receipt whose bound .lean file matches actual_sha."""
    canonical_map = _load_canonical_receipt_map()
    norm_source = source_rel.replace("\\", "/")
    canonical_receipt_path = canonical_map.get(norm_source)
    if canonical_receipt_path is None or not canonical_receipt_path.is_file():
        return False
    expected_lean_path = (_CANONICAL_REPO_ROOT / norm_source).resolve()
    if lean_path.resolve() != expected_lean_path:
        return False
    try:
        canonical = json.loads(canonical_receipt_path.read_text(encoding="utf-8"))
    except Exception:
        return False
    if canonical.get("verified") is not True:
        return False
    if str(canonical.get("source_sha256", "")).lower() != actual_sha.lower():
        return False
    if canonical.get("source") != norm_source:
        return False
    if canonical.get("direct_imports", {}) != content.get("direct_imports", {}):
        return False
    if canonical.get("theorems_checked") != content.get("theorems_checked"):
        return False
    if set(canonical.get("allowed_axioms", [])) != set(content.get("allowed_axioms", [])):
        return False
    can_deps = canonical.get("dependencies", {})
    cur_deps = content.get("dependencies", {})
    if not isinstance(can_deps, dict) or not isinstance(cur_deps, dict):
        return False
    if set(can_deps.keys()) != set(cur_deps.keys()):
        return False
    for k, v in can_deps.items():
        if not isinstance(v, list) or not isinstance(cur_deps.get(k), list):
            return False
        if set(v) != set(cur_deps[k]):
            return False
    return True


def _find_elan_tool(tool_name: str) -> str | None:
    found = shutil.which(tool_name)
    if found:
        return found
    elan_bin_dir = Path.home() / ".elan" / "bin"
    for suffix in (".exe", ""):
        cand = elan_bin_dir / f"{tool_name}{suffix}"
        if cand.is_file():
            return str(cand)
    return None


@functools.lru_cache(maxsize=1)
def _resolve_lean_executable() -> str | None:
    elan_bin = _find_elan_tool("elan")
    if elan_bin:
        try:
            res = subprocess.run(
                [elan_bin, "which", "lean"],
                cwd=_CANONICAL_REPO_ROOT if _CANONICAL_REPO_ROOT.is_dir() else None,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=15,
            )
            if res.returncode == 0 and res.stdout.strip():
                cand = Path(res.stdout.strip())
                if cand.is_file():
                    return str(cand)
        except Exception:
            pass
    lean_bin = _find_elan_tool("lean")
    if lean_bin:
        return lean_bin
    return None


@functools.lru_cache(maxsize=64)
def _run_lean_kernel_census(
    clean_source: str,
    full_names: tuple[str, ...],
    has_project_imports: bool,
) -> tuple[bool, str, dict[str, tuple[str, ...]]]:
    """Compile clean_source with #print axioms in the Lean 4 kernel and parse exact axiom footprints."""
    census = clean_source + "\n" + "\n".join(f"#print axioms {full}" for full in full_names) + "\n"
    stdout = ""
    stderr = ""
    returncode = 1

    if not has_project_imports:
        lean_exe = _resolve_lean_executable()
        if lean_exe is None:
            return False, "Lean 4 kernel executable unavailable on host", {}
        try:
            proc = subprocess.run(
                [lean_exe, "--stdin"],
                input=census,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=60,
            )
            returncode = proc.returncode
            stdout = proc.stdout
            stderr = proc.stderr
        except Exception as err:
            return False, f"Failed to execute Lean 4 kernel: {err}", {}
    else:
        lake_exe = _find_elan_tool("lake")
        if lake_exe is None or not _CANONICAL_REPO_ROOT.is_dir():
            return False, "Lake executable unavailable on host for module with imports", {}
        lake_dir = _CANONICAL_REPO_ROOT / ".lake"
        lake_dir.mkdir(exist_ok=True)
        try:
            with tempfile.TemporaryDirectory(prefix="omega-verify-", dir=lake_dir) as tmp_dir:
                tmp_file = Path(tmp_dir) / "VerifyCensus.lean"
                tmp_file.write_text(census, encoding="utf-8")
                proc = subprocess.run(
                    [lake_exe, "env", "lean", str(tmp_file)],
                    cwd=_CANONICAL_REPO_ROOT,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    timeout=90,
                )
                returncode = proc.returncode
                stdout = proc.stdout
                stderr = proc.stderr
        except Exception as err:
            return False, f"Failed to execute lake env lean: {err}", {}

    if returncode != 0:
        detail = (stdout + "\n" + stderr).strip()
        return False, f"Lean 4 kernel rejected proof source: {detail[:400]}", {}

    reported: dict[str, tuple[str, ...]] = {}
    combined_out = stdout + "\n" + stderr
    for full in full_names:
        pattern = r"'" + re.escape(full) + r"' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
        m = re.search(pattern, combined_out)
        if not m:
            return False, f"Missing kernel #print axioms report for theorem '{full}'", {}
        axioms = () if m.group(2) is None else tuple(x.strip() for x in m.group(2).split(",") if x.strip())
        reported[full] = axioms

    return True, "", reported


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
    *,
    run_kernel: bool = False,
) -> Outcome[ReceiptVerificationReport]:
    if "authority_effect" in content and content.get("authority_effect") != "None":
        return Refused(
            RefusalCode.SCOPE_VIOLATION,
            f"AuthorityEffect must be None in source-bound Lean receipt, got '{content.get('authority_effect')}'",
        )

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
    if (
        not isinstance(allowed_axioms, list)
        or any(not isinstance(a, str) for a in allowed_axioms)
        or len(allowed_axioms) != len(set(allowed_axioms))
        or not set(allowed_axioms).issubset(_ALLOWED_LEAN_AXIOMS)
    ):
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
    forbidden_match = _FORBIDDEN_LEAN_SOURCE_RE.search(clean_source)
    if forbidden_match:
        return Refused(
            RefusalCode.SCOPE_VIOLATION,
            f"Bound Lean source contains forbidden token '{forbidden_match.group(0).strip()}': {source_rel}",
        )

    # Verify direct_imports against import declarations in clean_source
    raw_imports = tuple(
        name
        for line in re.findall(r"^\s*import\s+([^\r\n]+)", clean_source, re.MULTILINE)
        for name in line.split()
    )
    non_std_imports = [
        name for name in raw_imports if not name.startswith("Init") and not name.startswith("Std")
    ]
    direct_imports = content.get("direct_imports", {})
    if not isinstance(direct_imports, dict):
        return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Field 'direct_imports' must be a JSON object")
    expected_import_keys = {f"lean4/{name.replace('.', '/')}.lean" for name in non_std_imports}
    if set(direct_imports.keys()) != expected_import_keys:
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Direct imports mismatch for {source_rel}: expected {sorted(expected_import_keys)}, got {sorted(direct_imports.keys())}",
        )
    for imp_rel, imp_sha in direct_imports.items():
        if not isinstance(imp_sha, str) or not _HEX64_RE.match(imp_sha):
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Invalid SHA-256 for direct import {imp_rel}")
        imp_path = _resolve_lean_source(path.resolve(), imp_rel, repo_root)
        if imp_path is None:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, f"Direct import file not found: {imp_rel}")
        actual_imp_sha = hashlib.sha256(imp_path.read_bytes()).hexdigest()
        if actual_imp_sha != imp_sha.lower():
            return Refused(
                RefusalCode.CERTIFICATE_MISMATCH,
                f"Direct import SHA-256 mismatch for {imp_rel}: expected {imp_sha}, got {actual_imp_sha}",
            )
        imp_clean = _strip_lean_comments(imp_path.read_text(encoding="utf-8"))
        imp_forbidden = _FORBIDDEN_LEAN_SOURCE_RE.search(imp_clean)
        if imp_forbidden:
            return Refused(
                RefusalCode.SCOPE_VIOLATION,
                f"Direct import Lean source contains forbidden token '{imp_forbidden.group(0).strip()}': {imp_rel}",
            )

    thm_pairs = _extract_theorem_pairs(clean_source)
    short_names = [short for short, _ in thm_pairs]
    full_names = [full for _, full in thm_pairs]
    if not thm_pairs or len(short_names) != len(set(short_names)) or len(full_names) != len(set(full_names)):
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Bound Lean source has missing or duplicate theorem declarations: {source_rel}",
        )

    allowed_set = set(allowed_axioms)
    for dep_key, ax_list in deps.items():
        if not isinstance(dep_key, str) or not dep_key:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, "Invalid theorem key in receipt dependencies")
        if (
            not isinstance(ax_list, list)
            or any(not isinstance(a, str) for a in ax_list)
            or len(ax_list) != len(set(ax_list))
            or not set(ax_list).issubset(_ALLOWED_LEAN_AXIOMS)
            or not set(ax_list).issubset(allowed_set)
        ):
            return Refused(RefusalCode.SCOPE_VIOLATION, f"Theorem {dep_key} uses disallowed or duplicate axioms: {ax_list}")

    # Match every theorem in clean_source 1-to-1 against dependencies keys
    matched_dep_keys: set[str] = set()
    full_to_dep_key: dict[str, str] = {}
    for short, full in thm_pairs:
        stem_qualified = f"{lean_path.stem}.{short}"
        key_cand = None
        for cand in (short, full, stem_qualified):
            if cand in deps:
                key_cand = cand
                break
        if key_cand is None or key_cand in matched_dep_keys:
            return Refused(
                RefusalCode.CERTIFICATE_MISMATCH,
                f"Source theorem '{full}' missing from receipt dependencies in {source_rel}",
            )
        matched_dep_keys.add(key_cand)
        full_to_dep_key[full] = key_cand

    if matched_dep_keys != set(deps.keys()):
        extra = sorted(set(deps.keys()) - matched_dep_keys)
        return Refused(
            RefusalCode.CERTIFICATE_MISMATCH,
            f"Receipt dependencies contain undeclared theorem keys {extra} not in {source_rel}",
        )

    # Verify via canonical reviewed receipt registry OR live Lean 4 kernel compilation + #print axioms
    if run_kernel or not _is_canonical_reviewed_receipt(lean_path, source_rel, actual_sha, content):
        ok, err_msg, kernel_axioms = _run_lean_kernel_census(
            clean_source,
            tuple(full_names),
            has_project_imports=bool(non_std_imports),
        )
        if not ok:
            return Refused(RefusalCode.CERTIFICATE_MISMATCH, err_msg)
        for full in full_names:
            dep_key = full_to_dep_key[full]
            declared_set = set(deps[dep_key])
            actual_set = set(kernel_axioms.get(full, ()))
            if not actual_set.issubset(_ALLOWED_LEAN_AXIOMS) or not actual_set.issubset(allowed_set):
                return Refused(
                    RefusalCode.SCOPE_VIOLATION,
                    f"Kernel reported disallowed axioms {sorted(actual_set)} for theorem {full}",
                )
            if actual_set != declared_set:
                return Refused(
                    RefusalCode.CERTIFICATE_MISMATCH,
                    f"Forged axiom footprint for theorem '{full}': receipt claimed {sorted(declared_set)}, kernel reported {sorted(actual_set)}",
                )

    ns_match = re.search(r"^\s*namespace\s+([A-Za-z0-9_.]+)", clean_source, re.MULTILINE)
    ns_prefix = (ns_match.group(1).strip() + ".") if ns_match else ""
    verified_names: list[str] = []
    for short, full in thm_pairs:
        dep_key = full_to_dep_key[full]
        for candidate_name in (dep_key, full, (ns_prefix + short) if ns_prefix else short):
            if candidate_name and candidate_name not in verified_names:
                verified_names.append(candidate_name)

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
    *,
    run_kernel: bool = False,
) -> Outcome[ReceiptVerificationReport]:
    """Verify integrity, authority effects, schema, and cryptographic digest of a JSON receipt.

    Supports two fail-closed schemas:
    1. Source-bound Lean verification receipt (`source`, `source_sha256`, `dependencies`, `verified=true`),
       verifying the bound `.lean` file's SHA-256 digest, absence of forbidden tokens, exact theorem inventory,
       direct imports, and canonical or Lean 4 kernel `#print axioms` verification before populating `theorems_verified`.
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
        return _verify_source_bound_lean_receipt(path, content, root_path, run_kernel=run_kernel)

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
