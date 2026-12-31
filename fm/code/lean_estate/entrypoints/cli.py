"""Command line and composition root for lean_estate.

    python -m lean_estate inventory
    python -m lean_estate batch --id ALG-001 --prefix Math/Gln/ForMathlib/Algebra ...
    python -m lean_estate refresh -math-openai -dry-run      (same switches as refresh_math_repos.py)
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from lean_estate.domain.values import Refusal
from lean_estate.infrastructure.alephir_imports import REPO, AlephIRImportParser
from lean_estate.infrastructure.fs_scanner import FileSystemScanner, count_lean_files
from lean_estate.infrastructure.jsonl_inventory_store import JsonlInventoryStore
from lean_estate.infrastructure.provenance_sources import RepositoryProvenance
from lean_estate.infrastructure.resource_meter import ProcessResourceMeter
from lean_estate.infrastructure.sqlite_scratch import SqliteScratch
from lean_estate.use_cases.build_inventory import InventoryBuilder, InventoryDeps
from lean_estate.use_cases.select_batch import select_batch

DEFAULT_ROOT = REPO / "fm" / "lean"


def compose(root: Path, trace_heap: bool = False) -> InventoryDeps:
    root = Path(root).resolve()
    root_rel = root.relative_to(REPO).as_posix() if root.is_relative_to(REPO) else root.name
    return InventoryDeps(
        scanner=FileSystemScanner(root),
        parser=AlephIRImportParser(),
        store=JsonlInventoryStore(root, root_rel),
        provenance=RepositoryProvenance(root, root_rel),
        scratch=SqliteScratch(),
        meter=ProcessResourceMeter(trace_heap),
        recount=lambda: count_lean_files(root),
        root_rel=root_rel,
    )


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="python -m lean_estate", description="The FM Lean estate.")
    sub = parser.add_subparsers(dest="command", required=True)
    inventory = sub.add_parser("inventory", help="Build or update _lean_tree/_processing/_summary.")
    inventory.add_argument("--root", type=Path, default=DEFAULT_ROOT)
    inventory.add_argument("--trace-heap", action="store_true", help="Also measure the Python heap peak (slower).")
    batch = sub.add_parser("batch", help="Write a digestion batch manifest from the inventory.")
    batch.add_argument("--root", type=Path, default=DEFAULT_ROOT)
    batch.add_argument("--id", required=True)
    batch.add_argument("--prefix", action="append", required=True)
    batch.add_argument("--no-statement-scan", action="store_true")
    sub.add_parser("refresh", help="Refresh math checkouts (all following arguments go to refresh_math_repos).",
                   add_help=False)
    return parser


def main(argv: list[str] | None = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    if argv[:1] == ["refresh"]:
        from refresh_math_repos import main as refresh_main

        return refresh_main(argv[1:])
    args = build_parser().parse_args(argv)
    if args.command == "inventory":
        summary = InventoryBuilder(compose(args.root, args.trace_heap)).run()
        print(json.dumps({"counts": {k: summary["counts"][k] for k in ("lean_files", "bytes", "shards")},
                          "reconciled": summary["reconciliation"]["match"],
                          "changes": {k: v for k, v in summary["changes"].items() if not k.endswith("_sample")},
                          "run": summary["run"]}, indent=2))
        return 0 if summary["reconciliation"]["match"] else 1
    result = select_batch(compose(args.root), args.id, args.prefix, not args.no_statement_scan)
    if isinstance(result, Refusal):
        print(json.dumps({"refusal": result.to_json()}), file=sys.stderr)
        return 2
    print(json.dumps(result.value["counts"], indent=2))
    return 0
