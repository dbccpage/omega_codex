"""CLI entrypoint for claim-ID bijection auditing. AuthorityEffect: None."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path
from typing import List, Optional

from anomalon.omega_engine.operations.frontend.presenters.claim_id_bijection_presenter import (
    ClaimIdBijectionPresenter,
)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="claim_bijection_app", description="Claim-ID bijection checker")
    parser.add_argument("--programme-root", type=Path, help="Program root path")
    parser.add_argument("--estate-all", action="store_true", help="Scan all published research series")
    parser.add_argument("--paper", type=Path, action="append", default=[], help="Single paper path")
    default_json = Path(__file__).resolve().parents[3] / "evidence" / "claim_bijection_report.json"
    parser.add_argument("--json", type=Path, nargs="?", const=default_json, help="Write JSON report")
    parser.add_argument("--strict", action="store_true", help="Exit 1 on any REPAIRABLE")
    parser.add_argument("--allow-repairable", action="store_true", help="Exit 0 even if REPAIRABLE")
    return parser


def main(argv: Optional[List[str]] = None) -> int:
    return ClaimIdBijectionPresenter.run_audit(build_parser().parse_args(argv))


if __name__ == "__main__":
    sys.exit(main())
