"""Local CLI for typed paper review snapshots and adversarial-loop replay."""

from __future__ import annotations

import argparse
import json
import sqlite3
from pathlib import Path

from apps.codex_papers.infrastructure.persistence.paper_review_sqlite import save_run

from .adversarial import load_bundle, replay


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("snapshot", "replay"))
    parser.add_argument("--manifest", required=True, type=Path)
    parser.add_argument("--repo-root", type=Path, default=Path.cwd())
    parser.add_argument("--output", type=Path)
    parser.add_argument("--database", type=Path)
    parser.add_argument("--run-id")
    args = parser.parse_args(argv)
    try:
        bundle = load_bundle(args.manifest)
        if args.command == "snapshot":
            print(bundle.snapshot_sha256)
            return 0
        if not args.output or bool(args.database) != bool(args.run_id):
            parser.error("replay requires --output; --database and --run-id must be paired")
        if args.output.exists():
            raise ValueError("receipt output must be new; existing files are never overwritten")
        if args.database and args.output.resolve() == args.database.resolve():
            raise ValueError("database and receipt output must be distinct")
        protected = {
            args.manifest.resolve(),
            *(args.repo_root / item.path for item in bundle.sources),
        }
        protected |= {args.repo_root / item.path for ev in bundle.evidence for item in ev.artifacts}
        if args.database and args.database.resolve() in {path.resolve() for path in protected}:
            raise ValueError("database must not alias a manifest, source or evidence file")
        receipt = replay(bundle, args.repo_root)
        if args.database:
            save_run(args.database, args.run_id, bundle, receipt)
        with args.output.open("x", encoding="utf-8", newline="\n") as stream:
            json.dump(receipt, stream, indent=2, ensure_ascii=False, allow_nan=False)
            stream.write("\n")
        print(json.dumps({"status": receipt["status"], "blockers": receipt["blockers"]}))
        return 0 if receipt["status"] == "READY_FOR_HUMAN_REVIEW" else 1
    except (OSError, ValueError, sqlite3.Error) as exc:
        print(json.dumps({"status": "INVALID_INPUT", "error": str(exc)}))
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
