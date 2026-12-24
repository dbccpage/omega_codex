#!/usr/bin/env python3
"""CLI for building and querying The Finite Library."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

if __package__ in {None, ""}:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from finite_library.builder import build_library, load_missing  # type: ignore
else:
    from .builder import build_library, load_missing


def _default_repo() -> Path:
    return Path(__file__).resolve().parents[4]


def _library_root(repo: Path) -> Path:
    return repo / "omega_engine" / "research" / "encyclopedia" / "library"


def _cmd_build(args: argparse.Namespace) -> int:
    summary = build_library(args.repo)
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


def _cmd_check(args: argparse.Namespace) -> int:
    root = _library_root(args.repo)
    required = [
        "objects.ndjson",
        "morphisms.ndjson",
        "obstructions.ndjson",
        "context.jsonld",
    ]
    missing_files = [name for name in required if not (root / name).exists()]
    obstructions = load_missing(root)
    result = {
        "library_root": str(root),
        "missing_files": missing_files,
        "obstructions": len(obstructions),
        "blocked": [o for o in obstructions if o.get("severity") == "BLOCKED"],
    }
    print(json.dumps(result, indent=2, sort_keys=True))
    return 2 if missing_files or result["blocked"] else 1 if obstructions else 0


def _cmd_source(args: argparse.Namespace) -> int:
    cert_dir = _library_root(args.repo) / "certificates"
    needle = args.path.replace("\\", "/")
    matches = []
    for cert in sorted(cert_dir.glob("*.json")):
        data = json.loads(cert.read_text(encoding="utf-8"))
        if needle in str(data.get("source", "")):
            matches.append(data)
    print(json.dumps(matches, indent=2, sort_keys=True))
    return 0 if matches else 1


def _cmd_query(args: argparse.Namespace) -> int:
    root = _library_root(args.repo)
    rows = load_missing(root)
    if args.missing:
        rows = [r for r in rows if r.get("resolved") is False]
    if args.type:
        rows = [r for r in rows if r.get("type") == args.type]
    print(json.dumps(rows, indent=2, sort_keys=True))
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="finite_library", description="Build/query The Finite Library"
    )
    parser.add_argument("--repo", type=Path, default=_default_repo())
    sub = parser.add_subparsers(dest="cmd", required=True)

    build = sub.add_parser("build", help="build Library artifacts from the ENC")
    build.set_defaults(func=_cmd_build)

    check = sub.add_parser(
        "check", help="check generated Library artifact presence and blockers"
    )
    check.set_defaults(func=_cmd_check)

    source = sub.add_parser("source", help="show source certificate(s)")
    source.add_argument("--path", required=True)
    source.set_defaults(func=_cmd_source)

    query = sub.add_parser("query", help="query obstructions")
    query.add_argument("--missing", action="store_true")
    query.add_argument("--type")
    query.set_defaults(func=_cmd_query)
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    args.repo = args.repo.resolve()
    return args.func(args)


if __name__ == "__main__":
    raise SystemExit(main())
