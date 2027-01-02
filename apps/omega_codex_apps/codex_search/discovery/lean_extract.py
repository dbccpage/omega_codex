"""Lean declaration metadata extraction pilot for fm/lean/Aleph.

Fixes P0/P1 extraction provenance and declaration identity issues:
1. Maintains an explicit scope stack (``namespace`` vs ``section``) so nested
   and sibling namespaces (e.g. ``namespace A / namespace B / end B / namespace C``)
   produce accurate fully qualified names ``A.B.t`` and ``A.C.t``.
2. Assigns independent identities:
   - ``source_occurrence_id = sha256(git_blob | path | line_start:line_end)``
   - ``elaborated_decl_id = sha256(dep_env_hash | module | fqn)`` (only for
     ``lean_environment`` records)
   and records explicit ``source_to_decl_correspondence`` links.
3. Emits the 6 typed verification fields (``extraction_method``,
   ``elaboration_status``, ``axiom_audit_status``, ``source_binding_status``,
   ``verification_receipt_id``, ``admission_status``) via ``make_verification_fields``.
"""

from __future__ import annotations

import argparse
import collections
import csv
import gzip
import hashlib
import json
import re
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from omega_engine_applications.omega_codex_apps.codex_search.discovery.host_verifier import (
    compute_dependency_environment_hash,
    make_verification_fields,
)
from fm.lean.Aleph.Education.build_aleph_dag import blank_noncode, parse_declarations

REPO_ROOT = Path(__file__).resolve().parents[4]
FM_LEAN = REPO_ROOT / "fm" / "lean"
LEAN_EXTRACTOR = Path(__file__).resolve().with_name("extract_aleph_env.lean")
INVENTORY_JSONL = REPO_ROOT / "apps" / "codex_search" / "state" / "lean_source_inventory.jsonl.gz"
OWNERS_TSV = FM_LEAN / "Verifications" / "aleph_declaration_owners_0a869c16.tsv"
DEFAULT_OUT = REPO_ROOT / "apps" / "codex_search" / "state" / "aleph_declarations_pilot.jsonl"
DEFAULT_RECEIPT = Path(__file__).resolve().parent / "receipts" / "aleph_extraction_receipt.json"

DOCSTRING_RE = re.compile(r"/--(.*?)-/", re.DOTALL)
NS_OPEN_RE = re.compile(r"^\s*namespace\s+([A-Za-z_«][^\s]*)\s*$")
SEC_OPEN_RE = re.compile(r"^\s*section(?:\s+([A-Za-z_«][^\s]*))?\s*$")
SCOPE_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z_«][^\s]*))?\s*$")


def _sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def compute_source_occurrence_id(git_blob: str, rel_path: str, line_start: int, line_end: int) -> str:
    return _sha256(f"{git_blob}|{rel_path}|{line_start}:{line_end}")


def compute_elaborated_decl_id(dep_env_hash: str, module: str, fqn: str) -> str:
    return _sha256(f"{dep_env_hash}|{module}|{fqn}")


def parse_declarations_with_namespaces(blanked: str) -> list[dict[str, Any]]:
    """Parse declarations while tracking exact Lean ``namespace`` and ``section`` scope stacks."""
    lines = blanked.splitlines()
    raw_decls = parse_declarations(blanked)
    decls_by_line = {int(d["line"]): d for d in raw_decls}

    # Stack entries: ("namespace", list_of_segments) or ("section", optional_name)
    scope_stack: list[tuple[str, list[str] | str | None]] = []
    ns_segments: list[str] = []

    def _rebuild_ns() -> None:
        ns_segments.clear()
        for kind, val in scope_stack:
            if kind == "namespace" and isinstance(val, list):
                ns_segments.extend(val)

    results: list[dict[str, Any]] = []
    for line_no, line in enumerate(lines, start=1):
        m_ns = NS_OPEN_RE.match(line)
        if m_ns:
            segs = [s for s in m_ns.group(1).split(".") if s]
            scope_stack.append(("namespace", segs))
            _rebuild_ns()
            continue

        m_sec = SEC_OPEN_RE.match(line)
        if m_sec:
            scope_stack.append(("section", m_sec.group(1)))
            continue

        m_end = SCOPE_END_RE.match(line)
        if m_end:
            end_name = m_end.group(1)
            if scope_stack:
                if end_name is None:
                    scope_stack.pop()
                else:
                    # Pop the matching named scope (checking top-down).
                    end_segs = [s for s in end_name.split(".") if s]
                    matched_idx = None
                    for idx in range(len(scope_stack) - 1, -1, -1):
                        skind, sval = scope_stack[idx]
                        if skind == "namespace" and sval == end_segs:
                            matched_idx = idx
                            break
                        if skind == "section" and sval == end_name:
                            matched_idx = idx
                            break
                    if matched_idx is not None:
                        del scope_stack[matched_idx:]
                _rebuild_ns()
            continue

        if line_no in decls_by_line:
            d = dict(decls_by_line[line_no])
            d["active_namespace"] = ".".join(ns_segments)
            results.append(d)

    return results


def _git_head() -> str:
    proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def _discover_compiled_aleph_modules(limit: int = 40) -> list[str]:
    base = FM_LEAN / ".lake" / "build" / "lib" / "lean"
    aleph_dir = base / "Aleph"
    if not aleph_dir.is_dir():
        return []
    mods: list[str] = []
    for p in sorted(aleph_dir.rglob("*.olean")):
        rel_parts = p.relative_to(base).with_suffix("").parts
        mod = ".".join(part if part.isidentifier() else f"«{part}»" for part in rel_parts)
        mods.append(mod)
    return mods[:limit]


def _run_elaborated_extractor(
    modules: list[str],
    *,
    dep_env_hash: str,
) -> tuple[list[dict[str, Any]], list[str]]:
    if not modules:
        return [], []
    records: list[dict[str, Any]] = []
    warnings: list[str] = []
    for start in range(0, len(modules), 15):
        batch = modules[start : start + 15]
        proc = subprocess.run(
            ["lake", "env", "lean", "--run", str(LEAN_EXTRACTOR), *batch],
            cwd=FM_LEAN,
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        for line in proc.stderr.splitlines():
            if line.strip():
                warnings.append(line.strip())
        for line in proc.stdout.splitlines():
            line = line.strip()
            if not line.startswith("{"):
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue
            axioms = rec.get("transitive_axioms") or []
            has_sorry = "sorryAx" in axioms
            rec["elaborated_decl_id"] = compute_elaborated_decl_id(
                dep_env_hash, rec["module"], rec["fqn"]
            )
            rec["dependency_environment_hash"] = dep_env_hash
            rec.update(
                make_verification_fields(
                    extraction_method="lean_environment",
                    elaboration_status="success",
                    axiom_audit_status="failed" if has_sorry else "passed",
                    source_binding_status="unbound",
                    verification_receipt_id=None,
                    admission_status="rejected" if has_sorry else "candidate",
                )
            )
            records.append(rec)
    return records, warnings


def _load_declaration_owners() -> dict[str, dict[str, str]]:
    owners: dict[str, dict[str, str]] = {}
    if not OWNERS_TSV.is_file():
        return owners
    with OWNERS_TSV.open("r", encoding="utf-8", errors="replace", newline="") as fh:
        reader = csv.DictReader(fh, delimiter="\t")
        for row in reader:
            new_fqn = (row.get("new_fqn") or "").strip()
            if new_fqn:
                owners[new_fqn] = {
                    "old_fqn": (row.get("old_fqn") or "").strip(),
                    "destination": (row.get("destination") or "").strip(),
                    "source": (row.get("source") or "").strip(),
                    "source_blob": (row.get("source_blob") or "").strip(),
                }
    return owners


def _split_signature_and_body(snippet: str) -> tuple[str, str]:
    depth = 0
    i = 0
    n = len(snippet)
    while i < n:
        ch = snippet[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and snippet.startswith(":=", i):
            return snippet[:i].strip(), snippet[i + 2 :].strip()
        i += 1
    return snippet.strip(), ""


def _extract_docstring_above(lines: list[str], line_start: int) -> str:
    idx = line_start - 2
    while idx >= 0 and not lines[idx].strip():
        idx -= 1
    if idx < 0 or "-/" not in lines[idx]:
        return ""
    buf: list[str] = []
    while idx >= 0:
        buf.append(lines[idx])
        if "/--" in lines[idx]:
            block = "\n".join(reversed(buf))
            m = DOCSTRING_RE.search(block)
            return m.group(1).strip() if m else ""
        if "/-" in lines[idx]:
            return ""
        idx -= 1
    return ""


def _extract_source_parsed_aleph(
    owners: dict[str, dict[str, str]],
    inventory_jsonl: Path = INVENTORY_JSONL,
) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    if not inventory_jsonl.is_file():
        return records
    with gzip.open(inventory_jsonl, "rt", encoding="utf-8") as fh:
        for line in fh:
            if not line.strip():
                continue
            mod_rec = json.loads(line)
            if mod_rec.get("owning_package") != "Aleph":
                continue
            rel_path = mod_rec["path"]
            abs_path = REPO_ROOT / rel_path
            if not abs_path.is_file():
                continue
            raw_text = abs_path.read_text(encoding="utf-8", errors="replace")
            raw_lines = raw_text.splitlines()
            blanked = blank_noncode(raw_text)
            decls = parse_declarations_with_namespaces(blanked)
            total_lines = len(raw_lines)
            imports = mod_rec.get("imports") or []

            for idx, d in enumerate(decls):
                name = d.get("name") or f"anonymous_instance_{d['line']}"
                active_ns = d.get("active_namespace") or ""
                if active_ns and "." not in name:
                    fqn = f"{active_ns}.{name}"
                elif active_ns and not name.startswith(active_ns + "."):
                    fqn = f"{active_ns}.{name}"
                else:
                    fqn = name
                l_start = int(d["line"])
                l_end = (int(decls[idx + 1]["line"]) - 1) if idx + 1 < len(decls) else total_lines
                l_end = max(l_start, l_end)
                snippet = "\n".join(raw_lines[l_start - 1 : l_end])
                sig, body = _split_signature_and_body(snippet)
                doc = _extract_docstring_above(raw_lines, l_start)
                owner_info = owners.get(fqn)
                occ_id = compute_source_occurrence_id(
                    mod_rec["git_blob"], rel_path, l_start, l_end
                )
                rec: dict[str, Any] = {
                    "source_occurrence_id": occ_id,
                    "fqn": fqn,
                    "short_name": name,
                    "active_namespace": active_ns,
                    "module": mod_rec["module_name"],
                    "path": rel_path,
                    "git_blob": mod_rec["git_blob"],
                    "sha256": mod_rec["sha256"],
                    "line_start": l_start,
                    "line_end": l_end,
                    "kind": d["kind"],
                    "visibility": d.get("visibility", "public"),
                    "signature_text": sig,
                    "body_text": body,
                    "source_text": snippet,
                    "docstring": doc,
                    "module_imports": imports,
                    "declaration_owner": owner_info,
                }
                rec.update(
                    make_verification_fields(
                        extraction_method="source_parser",
                        elaboration_status="unknown",
                        axiom_audit_status="unknown",
                        source_binding_status="unbound",
                        verification_receipt_id=None,
                        admission_status="candidate",
                    )
                )
                records.append(rec)
    return records


def run_extraction(
    *,
    out_jsonl: Path = DEFAULT_OUT,
    receipt_path: Path = DEFAULT_RECEIPT,
    olean_module_limit: int = 30,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    revision = _git_head()
    dep_env_hash = compute_dependency_environment_hash(FM_LEAN)
    compiled_mods = _discover_compiled_aleph_modules(limit=olean_module_limit)
    elab_records, elab_warnings = _run_elaborated_extractor(compiled_mods, dep_env_hash=dep_env_hash)
    owners = _load_declaration_owners()
    src_records = _extract_source_parsed_aleph(owners)

    elab_by_fqn = {r["fqn"]: r for r in elab_records}
    correspondences: list[dict[str, str]] = []
    for rec in src_records:
        if rec["fqn"] in elab_by_fqn:
            elab = elab_by_fqn[rec["fqn"]]
            correspondences.append(
                {
                    "source_occurrence_id": rec["source_occurrence_id"],
                    "elaborated_decl_id": elab["elaborated_decl_id"],
                    "fqn": rec["fqn"],
                }
            )
            rec["elaborated_decl_ref"] = elab["elaborated_decl_id"]

    merged = [*elab_records, *src_records]
    out_jsonl = out_jsonl.resolve()
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)
    with out_jsonl.open("w", encoding="utf-8") as fh:
        for r in merged:
            fh.write(json.dumps(r, ensure_ascii=False) + "\n")

    kind_counts = collections.Counter(r["kind"] for r in merged)
    method_counts = collections.Counter(r["extraction_method"] for r in merged)
    elab_passed = sum(
        1
        for r in merged
        if r.get("elaboration_status") == "success" and r.get("axiom_audit_status") == "passed"
    )
    axiom_counts = collections.Counter(
        ax for r in elab_records for ax in (r.get("transitive_axioms") or [])
    )

    receipt = {
        "schema": "aleph_declaration_extraction_receipt/v2",
        "authority_effect": "None",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "git_revision": revision,
        "dependency_environment_hash": dep_env_hash,
        "elapsed_seconds": round(time.perf_counter() - t0, 2),
        "compiled_olean_modules_probed": compiled_mods,
        "elaborated_records": len(elab_records),
        "elaborated_axiom_audit_passed": elab_passed,
        "elaborated_warnings_count": len(elab_warnings),
        "elaborated_warnings_sample": elab_warnings[:10],
        "source_parsed_aleph_records": len(src_records),
        "source_to_elaborated_correspondences": len(correspondences),
        "declaration_owners_rows": len(owners),
        "total_pilot_records": len(merged),
        "by_extraction_method": dict(sorted(method_counts.items())),
        "by_kind": dict(sorted(kind_counts.items())),
        "transitive_axioms_observed_in_elaborated": dict(sorted(axiom_counts.items())),
        "output_jsonl": str(out_jsonl.relative_to(REPO_ROOT)).replace("\\", "/"),
        "note": (
            "Independent typed fields separate extraction_method, elaboration_status, "
            "axiom_audit_status, source_binding_status, verification_receipt_id, and "
            "admission_status. Source-parsed records stay candidate/unknown."
        ),
    }
    receipt_path = receipt_path.resolve()
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Aleph declaration metadata extraction pilot")
    parser.add_argument("--out", default=str(DEFAULT_OUT))
    parser.add_argument("--receipt", default=str(DEFAULT_RECEIPT))
    parser.add_argument("--olean-limit", type=int, default=30)
    args = parser.parse_args(argv)
    receipt = run_extraction(
        out_jsonl=Path(args.out),
        receipt_path=Path(args.receipt),
        olean_module_limit=args.olean_limit,
    )
    print(
        json.dumps(
            {
                "elaborated_records": receipt["elaborated_records"],
                "source_parsed_aleph_records": receipt["source_parsed_aleph_records"],
                "elaborated_axiom_audit_passed": receipt["elaborated_axiom_audit_passed"],
                "source_to_elaborated_correspondences": receipt["source_to_elaborated_correspondences"],
                "elapsed_seconds": receipt["elapsed_seconds"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
