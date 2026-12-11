"""Lean declaration metadata extraction pilot for fm/lean/Aleph.

Combines:
1. Elaborated extraction via ``extract_aleph_env.lean`` (``Lean.importModules`` +
   ``Lean.collectAxioms``) for compiled ``.olean`` modules under
   ``fm/lean/.lake/build/lib/lean/Aleph``.
2. Source-parsed extraction for all tracked ``fm/lean/Aleph`` declarations from
   the deterministic source inventory, cross-referenced with
   ``fm/lean/Aleph/DeclarationOwners.tsv``.

Strictly distinguishes ``extraction_mode: "elaborated"`` (``kernel_verified``
true iff ``sorryAx`` is absent from transitive axioms) from
``extraction_mode: "source_parsed"`` (``kernel_verified: false``).
"""

from __future__ import annotations

import argparse
import collections
import csv
import gzip
import json
import re
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from fm.lean.Aleph.Education.build_aleph_dag import blank_noncode, parse_declarations

REPO_ROOT = Path(__file__).resolve().parents[3]
FM_LEAN = REPO_ROOT / "fm" / "lean"
LEAN_EXTRACTOR = Path(__file__).resolve().with_name("extract_aleph_env.lean")
INVENTORY_JSONL = REPO_ROOT / "apps" / "codex_search" / "state" / "lean_source_inventory.jsonl.gz"
OWNERS_TSV = FM_LEAN / "Aleph" / "DeclarationOwners.tsv"
DEFAULT_OUT = REPO_ROOT / "apps" / "codex_search" / "state" / "aleph_declarations_pilot.jsonl"
DEFAULT_RECEIPT = Path(__file__).resolve().parent / "receipts" / "aleph_extraction_receipt.json"

DOCSTRING_RE = re.compile(r"/--(.*?)-/", re.DOTALL)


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


def _run_elaborated_extractor(modules: list[str]) -> tuple[list[dict[str, Any]], list[str]]:
    if not modules:
        return [], []
    records: list[dict[str, Any]] = []
    warnings: list[str] = []
    # Run in bounded batches of 15 modules so memory stays small.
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
            rec["kernel_verified"] = "sorryAx" not in axioms
            rec["verification_basis"] = "olean_elaborated"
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
    """Split a Lean declaration snippet into header/type signature and proof/def body."""
    # Look for top-level ' := ' outside nested parens/brackets/braces.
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
            decls = parse_declarations(blanked)
            total_lines = len(raw_lines)
            namespaces = mod_rec.get("namespaces") or []
            primary_ns = namespaces[0] if namespaces else ""
            imports = mod_rec.get("imports") or []

            for idx, d in enumerate(decls):
                name = d.get("name") or f"anonymous_instance_{d['line']}"
                fqn = f"{primary_ns}.{name}" if primary_ns and "." not in name else name
                l_start = int(d["line"])
                l_end = (int(decls[idx + 1]["line"]) - 1) if idx + 1 < len(decls) else total_lines
                l_end = max(l_start, l_end)
                snippet = "\n".join(raw_lines[l_start - 1 : l_end])
                sig, body = _split_signature_and_body(snippet)
                doc = _extract_docstring_above(raw_lines, l_start)
                owner_info = owners.get(fqn)
                records.append(
                    {
                        "fqn": fqn,
                        "short_name": name,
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
                        "extraction_mode": "source_parsed",
                        "kernel_verified": False,
                        "verification_basis": "source_parsed_only",
                    }
                )
    return records


def run_extraction(
    *,
    out_jsonl: Path = DEFAULT_OUT,
    receipt_path: Path = DEFAULT_RECEIPT,
    olean_module_limit: int = 30,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    revision = _git_head()
    compiled_mods = _discover_compiled_aleph_modules(limit=olean_module_limit)
    elab_records, elab_warnings = _run_elaborated_extractor(compiled_mods)
    owners = _load_declaration_owners()
    src_records = _extract_source_parsed_aleph(owners)

    elab_by_fqn = {r["fqn"]: r for r in elab_records}
    merged: list[dict[str, Any]] = []
    seen_fqns: set[str] = set()

    for rec in elab_records:
        seen_fqns.add(rec["fqn"])
        merged.append(rec)
    for rec in src_records:
        if rec["fqn"] in elab_by_fqn:
            rec["elaborated_match"] = elab_by_fqn[rec["fqn"]]
        merged.append(rec)

    out_jsonl = out_jsonl.resolve()
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)
    with out_jsonl.open("w", encoding="utf-8") as fh:
        for r in merged:
            fh.write(json.dumps(r, ensure_ascii=False) + "\n")

    kind_counts = collections.Counter(r["kind"] for r in merged)
    mode_counts = collections.Counter(r["extraction_mode"] for r in merged)
    verified_count = sum(1 for r in merged if r.get("kernel_verified"))
    axiom_counts = collections.Counter(
        ax for r in elab_records for ax in (r.get("transitive_axioms") or [])
    )

    receipt = {
        "schema": "aleph_declaration_extraction_receipt/v1",
        "authority_effect": "None",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "git_revision": revision,
        "elapsed_seconds": round(time.perf_counter() - t0, 2),
        "compiled_olean_modules_probed": compiled_mods,
        "elaborated_records": len(elab_records),
        "elaborated_kernel_verified_no_sorry": verified_count,
        "elaborated_warnings_count": len(elab_warnings),
        "elaborated_warnings_sample": elab_warnings[:10],
        "source_parsed_aleph_records": len(src_records),
        "declaration_owners_rows": len(owners),
        "total_pilot_records": len(merged),
        "by_extraction_mode": dict(sorted(mode_counts.items())),
        "by_kind": dict(sorted(kind_counts.items())),
        "transitive_axioms_observed_in_elaborated": dict(sorted(axiom_counts.items())),
        "output_jsonl": str(out_jsonl.relative_to(REPO_ROOT)).replace("\\", "/"),
        "note": (
            "Elaborated records come from prebuilt .olean closures; source_parsed records "
            "explicitly carry kernel_verified=false and must not be treated as kernel-checked."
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
                "kernel_verified": receipt["elaborated_kernel_verified_no_sorry"],
                "elapsed_seconds": receipt["elapsed_seconds"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

