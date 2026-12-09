"""CLI entrypoint for Local CI execution and receipt verification. AuthorityEffect: None."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path
from typing import Sequence

from anomalon.omega_engine.operations.frontend.presenters.cli_view import CliView


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="python -m anomalon.omega_engine.operations.frontend.cli.local_ci_cli",
        description="Local CI Execution, Gate Resolution, & Receipt Witness Runner",
    )
    parser.add_argument("--base", default=None, help="Base git revision/commit OID")
    parser.add_argument("--head", default=None, help="Target head git revision/commit OID")
    parser.add_argument("--output", type=Path, default=None, help="Path to write execution receipt JSON artifact")
    parser.add_argument("--catalog", action="store_true", help="Display immutable gate catalog specification")
    parser.add_argument("--json", action="store_true", help="Output structured JSON payload")
    parser.add_argument("--pre-clean-teamwork", action="store_true", help="Execute automated pre-clean harvest gate")
    parser.add_argument(
        "--checklist-gate",
        action="store_true",
        help="Execute optional republication checklist integrity gate",
    )
    parser.add_argument(
        "--code-scoring-gate",
        action="store_true",
        help="Execute optional code scoring evaluator gate (advisory/standby by default)",
    )
    parser.add_argument(
        "--enforce-code-scoring",
        action="store_true",
        help="Enforce minimum passing grade for code scoring gate",
    )
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8", errors="replace")
    return CliView.run_cli_flow(build_parser().parse_args(argv))


if __name__ == "__main__":
    sys.exit(main())
