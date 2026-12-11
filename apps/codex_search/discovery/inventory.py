"""Deterministic source inventory for tracked Lean files under fm/lean/{Aleph,Math,Sciences}.

Enumerates files strictly via ``git ls-files -s`` (never recursive worktree or
``.lake`` walks), computes exact SHA-256, Git blob IDs, module names, imports,
namespaces, declaration spans, license provenance, and verification status.
Distinguishes exact byte duplicates from distinct source occurrences without
deleting or merging any declaration. Zero LLM calls.
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import csv
import gzip
import hashlib
import json
import os
import re
import subprocess
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from fm.lean.Aleph.Education.build_aleph_dag import (
    TOOLCHAIN_ROOTS,
    blank_noncode,
    header_imports,
    parse_declarations,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
FM_LEAN = REPO_ROOT / "fm" / "lean"
DEFAULT_JSONL = REPO_ROOT / "apps" / "codex_search" / "state" / "lean_source_inventory.jsonl.gz"
DEFAULT_RECEIPT = Path(__file__).resolve().parent / "receipts" / "lean_inventory_receipt.json"

TARGET_SPECS = [
    "fm/lean/Aleph.lean",
    "fm/lean/Aleph",
    "fm/lean/Math",
    "fm/lean/Sciences",
]

NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z_«][^\s]*)\s*$")


def _git_head(root: Path = REPO_ROOT) -> str:
    proc = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=root,
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def _read_toolchain(path: Path) -> str:
    if path.is_file():
        return path.read_text(encoding="utf-8", errors="replace").strip()
    return "unknown"


def _load_license_notices(root: Path = REPO_ROOT) -> dict[str, list[dict[str, str]]]:
    tsv_path = root / "fm" / "lean" / "_licenses" / "source_notices.tsv"
    notices: dict[str, list[dict[str, str]]] = collections.defaultdict(list)
    if not tsv_path.is_file():
        return notices
    with tsv_path.open("r", encoding="utf-8", errors="replace", newline="") as fh:
        reader = csv.DictReader(fh, delimiter="\t")
        for row in reader:
            rel = (row.get("source_path") or row.get("path") or "").strip().replace("\\", "/")
            if not rel:
                continue
            if not rel.startswith("fm/lean/"):
                rel = f"fm/lean/{rel.lstrip('/')}"
            notices[rel].append(
                {
                    "provider": (row.get("provider") or "").strip(),
                    "credit": (row.get("credit") or row.get("notice") or "").strip()[:200],
                }
            )
    return notices


def _owning_package(rel_path: str) -> str:
    if rel_path == "fm/lean/Aleph.lean" or rel_path.startswith("fm/lean/Aleph/"):
        return "Aleph"
    if rel_path.startswith("fm/lean/Math/"):
        return "Math"
    if rel_path.startswith("fm/lean/Sciences/"):
        return "Sciences"
    return "Other"


def module_name_for_path(rel_path: str, package: str) -> str:
    """Resolve Lean module name according to its Lake srcDir."""
    prefix = "fm/lean/Math/" if package == "Math" else "fm/lean/"
    inner = rel_path[len(prefix) :] if rel_path.startswith(prefix) else rel_path
    if inner.endswith(".lean"):
        inner = inner[:-5]
    parts = [p for p in inner.split("/") if p]
    rendered = [p if p.isidentifier() else f"«{p}»" for p in parts]
    return ".".join(rendered)


def _extract_namespaces(blanked: str) -> list[str]:
    found: list[str] = []
    seen: set[str] = set()
    for line in blanked.splitlines():
        m = NAMESPACE_RE.match(line)
        if m:
            ns = m.group(1)
            if ns not in seen:
                seen.add(ns)
                found.append(ns)
    return found


def _parse_single_file(item: tuple[str, str, str, str, str | None]) -> dict[str, Any]:
    """Worker-safe deterministic Lean source parser."""
    rel_path, git_blob, package, toolchain, olean_rel = item
    abs_path = REPO_ROOT / rel_path
    raw_bytes = abs_path.read_bytes()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    text = raw_bytes.decode("utf-8", errors="replace")
    lines = text.splitlines()
    total_lines = len(lines)

    imports, saw_prelude = header_imports(text)
    blanked = blank_noncode(text)
    namespaces = _extract_namespaces(blanked)
    decls = parse_declarations(blanked)
    for idx, d in enumerate(decls):
        line_start = int(d["line"])
        next_start = int(decls[idx + 1]["line"]) - 1 if idx + 1 < len(decls) else total_lines
        d["line_start"] = line_start
        d["line_end"] = max(line_start, next_start)

    return {
        "path": rel_path,
        "git_blob": git_blob,
        "sha256": sha256,
        "owning_package": package,
        "toolchain": toolchain,
        "module_name": module_name_for_path(rel_path, package),
        "byte_size": len(raw_bytes),
        "line_count": total_lines,
        "saw_prelude": saw_prelude,
        "imports": [imp["name"] for imp in imports],
        "namespaces": namespaces,
        "declarations": [
            {
                "kind": d["kind"],
                "name": d.get("name"),
                "visibility": d.get("visibility", "public"),
                "line_start": d["line_start"],
                "line_end": d["line_end"],
            }
            for d in decls
        ],
        "verification_status": "olean_present" if olean_rel else "source_parsed",
        "olean_path": olean_rel,
    }


def _collect_olean_map() -> dict[str, str]:
    """Map module names to existing .olean relative paths without walking unrelated trees."""
    oleans: dict[str, str] = {}
    for base in (FM_LEAN / ".lake" / "build" / "lib" / "lean", FM_LEAN / "Math" / ".lake" / "build" / "lib" / "lean"):
        if not base.is_dir():
            continue
        for p in base.rglob("*.olean"):
            rel_parts = p.relative_to(base).with_suffix("").parts
            mod = ".".join(part if part.isidentifier() else f"«{part}»" for part in rel_parts)
            oleans[mod] = str(p.relative_to(REPO_ROOT)).replace("\\", "/")
    return oleans


def _tracked_lean_items(root: Path = REPO_ROOT) -> list[tuple[str, str]]:
    proc = subprocess.run(
        ["git", "ls-files", "-s", "--", *TARGET_SPECS],
        cwd=root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    items: list[tuple[str, str]] = []
    for line in proc.stdout.splitlines():
        if not line:
            continue
        meta, path = line.split("\t", 1)
        if not path.endswith(".lean"):
            continue
        parts = meta.split()
        git_blob = parts[1] if len(parts) >= 2 else ""
        items.append((path.replace("\\", "/"), git_blob))
    return items


def build_inventory(
    *,
    out_jsonl: Path = DEFAULT_JSONL,
    receipt_path: Path = DEFAULT_RECEIPT,
    max_workers: int | None = None,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    revision = _git_head()
    root_tc = _read_toolchain(FM_LEAN / "lean-toolchain")
    math_tc = _read_toolchain(FM_LEAN / "Math" / "lean-toolchain")
    olean_map = _collect_olean_map()
    license_notices = _load_license_notices()
    tracked = _tracked_lean_items()

    # Build module -> tracked path map first so every import can resolve to a source identity.
    module_to_paths: dict[str, list[str]] = collections.defaultdict(list)
    work_items: list[tuple[str, str, str, str, str | None]] = []
    for rel_path, git_blob in tracked:
        pkg = _owning_package(rel_path)
        tc = math_tc if pkg == "Math" else root_tc
        mod = module_name_for_path(rel_path, pkg)
        module_to_paths[mod].append(rel_path)
        work_items.append((rel_path, git_blob, pkg, tc, olean_map.get(mod)))

    out_jsonl = out_jsonl.resolve()
    receipt_path = receipt_path.resolve()
    workers = max_workers or min(12, max(2, (os.cpu_count() or 4)))
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)

    by_pkg: dict[str, dict[str, int]] = collections.defaultdict(
        lambda: {"files": 0, "declarations": 0, "bytes": 0, "olean_present": 0, "source_parsed": 0}
    )
    by_toolchain: dict[str, int] = collections.Counter()
    by_decl_kind: dict[str, int] = collections.Counter()
    sha_to_paths: dict[str, list[str]] = collections.defaultdict(list)
    resolved_imports = 0
    toolchain_imports = 0
    unresolved_imports = 0
    total_decls = 0
    total_bytes = 0

    with (
        gzip.open(out_jsonl, "wt", encoding="utf-8") as gz_out,
        concurrent.futures.ProcessPoolExecutor(max_workers=workers) as pool,
    ):
        for rec in pool.map(_parse_single_file, work_items, chunksize=500):
            rel_path = rec["path"]
            pkg = rec["owning_package"]
            resolved: list[dict[str, Any]] = []
            for imp in rec["imports"]:
                root_seg = imp.split(".", 1)[0]
                if imp in module_to_paths:
                    resolved.append({"module": imp, "kind": "tracked_source", "paths": module_to_paths[imp]})
                    resolved_imports += 1
                elif root_seg in TOOLCHAIN_ROOTS:
                    resolved.append({"module": imp, "kind": "toolchain_root", "paths": []})
                    toolchain_imports += 1
                else:
                    resolved.append({"module": imp, "kind": "unresolved_external", "paths": []})
                    unresolved_imports += 1

            pkg_license = "Apache-2.0 (OAI math intake)" if pkg == "Math" else "omega_codex repository"
            file_notices = license_notices.get(rel_path, [])
            full_rec = {
                "repo": "omega_codex",
                "revision": revision,
                **rec,
                "resolved_source_identities": resolved,
                "license_provenance": {
                    "package_default": pkg_license,
                    "source_notices": file_notices,
                },
            }
            gz_out.write(json.dumps(full_rec, ensure_ascii=False) + "\n")

            decls = rec["declarations"]
            n_decls = len(decls)
            total_decls += n_decls
            total_bytes += rec["byte_size"]
            by_pkg[pkg]["files"] += 1
            by_pkg[pkg]["declarations"] += n_decls
            by_pkg[pkg]["bytes"] += rec["byte_size"]
            by_pkg[pkg][rec["verification_status"]] += 1
            by_toolchain[rec["toolchain"]] += 1
            for d in decls:
                by_decl_kind[d["kind"]] += 1
            sha_to_paths[rec["sha256"]].append(rel_path)

    dup_groups = [
        {"sha256": sha, "count": len(paths), "paths": paths[:10]}
        for sha, paths in sha_to_paths.items()
        if len(paths) > 1
    ]
    dup_groups.sort(key=lambda g: (-g["count"], g["sha256"]))
    elapsed = round(time.perf_counter() - t0, 2)

    receipt = {
        "schema": "aleph_lean_source_inventory_receipt/v1",
        "authority_effect": "None",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "repo": "omega_codex",
        "git_revision": revision,
        "target_specs": TARGET_SPECS,
        "inventory_jsonl_gz": str(out_jsonl.relative_to(REPO_ROOT)).replace("\\", "/"),
        "elapsed_seconds": elapsed,
        "workers": workers,
        "total_files": len(tracked),
        "distinct_sha256": len(sha_to_paths),
        "exact_duplicate_groups_count": len(dup_groups),
        "exact_duplicate_extra_occurrences": sum(g["count"] - 1 for g in dup_groups),
        "top_exact_duplicate_groups": dup_groups[:15],
        "total_bytes": total_bytes,
        "total_declarations": total_decls,
        "by_package": dict(sorted(by_pkg.items())),
        "by_toolchain": dict(sorted(by_toolchain.items())),
        "by_declaration_kind": dict(sorted(by_decl_kind.items())),
        "import_resolution": {
            "tracked_source": resolved_imports,
            "toolchain_root": toolchain_imports,
            "unresolved_external": unresolved_imports,
        },
        "note": (
            "Exact duplicates share SHA-256 bytes across distinct tracked paths and are "
            "retained as separate source occurrences; no declarations were merged or deleted."
        ),
    }
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return receipt


def receipt_from_jsonl(
    *,
    jsonl_path: Path = DEFAULT_JSONL,
    receipt_path: Path = DEFAULT_RECEIPT,
) -> dict[str, Any]:
    """Build the deterministic summary receipt from an existing complete inventory JSONL.gz."""
    t0 = time.perf_counter()
    jsonl_path = jsonl_path.resolve()
    receipt_path = receipt_path.resolve()
    by_pkg: dict[str, dict[str, int]] = collections.defaultdict(
        lambda: {"files": 0, "declarations": 0, "bytes": 0, "olean_present": 0, "source_parsed": 0}
    )
    by_toolchain: dict[str, int] = collections.Counter()
    by_decl_kind: dict[str, int] = collections.Counter()
    sha_to_paths: dict[str, list[str]] = collections.defaultdict(list)
    resolved_imports = 0
    toolchain_imports = 0
    unresolved_imports = 0
    total_decls = 0
    total_bytes = 0
    total_files = 0
    revision = _git_head()

    with gzip.open(jsonl_path, "rt", encoding="utf-8") as gz_in:
        for line in gz_in:
            if not line.strip():
                continue
            rec = json.loads(line)
            total_files += 1
            revision = rec.get("revision", revision)
            pkg = rec["owning_package"]
            decls = rec["declarations"]
            n_decls = len(decls)
            total_decls += n_decls
            total_bytes += int(rec["byte_size"])
            by_pkg[pkg]["files"] += 1
            by_pkg[pkg]["declarations"] += n_decls
            by_pkg[pkg]["bytes"] += int(rec["byte_size"])
            by_pkg[pkg][rec["verification_status"]] += 1
            by_toolchain[rec["toolchain"]] += 1
            for d in decls:
                by_decl_kind[d["kind"]] += 1
            sha_to_paths[rec["sha256"]].append(rec["path"])
            for imp in rec.get("resolved_source_identities", []):
                kind = imp.get("kind")
                if kind == "tracked_source":
                    resolved_imports += 1
                elif kind == "toolchain_root":
                    toolchain_imports += 1
                else:
                    unresolved_imports += 1

    dup_groups = [
        {"sha256": sha, "count": len(paths), "paths": paths[:10]}
        for sha, paths in sha_to_paths.items()
        if len(paths) > 1
    ]
    dup_groups.sort(key=lambda g: (-g["count"], g["sha256"]))
    elapsed = round(time.perf_counter() - t0, 2)
    receipt = {
        "schema": "aleph_lean_source_inventory_receipt/v1",
        "authority_effect": "None",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "repo": "omega_codex",
        "git_revision": revision,
        "target_specs": TARGET_SPECS,
        "inventory_jsonl_gz": str(jsonl_path.relative_to(REPO_ROOT)).replace("\\", "/"),
        "elapsed_seconds": elapsed,
        "workers": 1,
        "total_files": total_files,
        "distinct_sha256": len(sha_to_paths),
        "exact_duplicate_groups_count": len(dup_groups),
        "exact_duplicate_extra_occurrences": sum(g["count"] - 1 for g in dup_groups),
        "top_exact_duplicate_groups": dup_groups[:15],
        "total_bytes": total_bytes,
        "total_declarations": total_decls,
        "by_package": dict(sorted(by_pkg.items())),
        "by_toolchain": dict(sorted(by_toolchain.items())),
        "by_declaration_kind": dict(sorted(by_decl_kind.items())),
        "import_resolution": {
            "tracked_source": resolved_imports,
            "toolchain_root": toolchain_imports,
            "unresolved_external": unresolved_imports,
        },
        "note": (
            "Exact duplicates share SHA-256 bytes across distinct tracked paths and are "
            "retained as separate source occurrences; no declarations were merged or deleted."
        ),
    }
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Deterministic tracked Lean source inventory")
    parser.add_argument("--out-jsonl", default=str(DEFAULT_JSONL))
    parser.add_argument("--receipt", default=str(DEFAULT_RECEIPT))
    parser.add_argument("--workers", type=int, default=None)
    parser.add_argument("--from-existing-jsonl", action="store_true")
    args = parser.parse_args(argv)
    if args.from_existing_jsonl:
        receipt = receipt_from_jsonl(
            jsonl_path=Path(args.out_jsonl),
            receipt_path=Path(args.receipt),
        )
    else:
        receipt = build_inventory(
            out_jsonl=Path(args.out_jsonl),
            receipt_path=Path(args.receipt),
            max_workers=args.workers,
        )
    print(
        json.dumps(
            {
                "total_files": receipt["total_files"],
                "distinct_sha256": receipt["distinct_sha256"],
                "total_declarations": receipt["total_declarations"],
                "elapsed_seconds": receipt["elapsed_seconds"],
                "by_package": receipt["by_package"],
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

