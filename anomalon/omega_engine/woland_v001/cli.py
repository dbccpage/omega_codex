"""Entry point for one v001 run.

``py -3.12 -m anomalon.omega_engine.woland_v001.cli run --prompt <path> --out <run dir>``

``--dry-run`` uses canned responses and opens no socket.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from anomalon.omega_engine.woland_v001.swarm import run


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="woland_v001")
    sub = parser.add_subparsers(dest="command", required=True)
    run_parser = sub.add_parser("run")
    run_parser.add_argument("--prompt", required=True, type=Path)
    run_parser.add_argument("--out", required=True, type=Path)
    run_parser.add_argument("--dry-run", action="store_true")
    run_parser.add_argument("--cost-ceiling", type=int, default=0)
    run_parser.add_argument("--propose-antibody", action="store_true")
    run_parser.add_argument("--binary", type=Path, default=None)
    args = parser.parse_args(argv)
    if args.command != "run":
        return 2
    command = " ".join(sys.argv if argv is None else ["woland_v001", *argv])
    try:
        receipt = run(
            args.prompt,
            args.out,
            dry_run=args.dry_run,
            command=command,
            cost_ceiling=args.cost_ceiling,
            propose_antibody=args.propose_antibody,
            binary=args.binary,
        )
    except (OSError, ValueError, FileNotFoundError) as exc:
        print(str(exc), file=sys.stderr)
        return 1
    print(receipt["status"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
