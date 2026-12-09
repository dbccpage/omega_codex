#!/usr/bin/env python3
"""CLI runner for generating release candidate gate receipt. AuthorityEffect: None."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from anomalon.omega_engine.operations.domain.release.errors import ReleaseMeasurementError
from anomalon.omega_engine.operations.frontend.presenters.rc_receipt_presenter import RcReceiptPresenter
from anomalon.omega_engine.operations.infrastructure.release.adapters import live_measurement_ports
from anomalon.omega_engine.operations.use_cases.release.rc_gate_receipt import generate_rc_receipt

REPO_ROOT = Path(__file__).resolve().parents[3]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", "-o", default=None, help="Path to write rc_gate_receipt.json")
    parser.add_argument("--json", action="store_true", help="Output JSON payload to stdout")
    args = parser.parse_args(argv)
    try:
        receipt = generate_rc_receipt(live_measurement_ports(REPO_ROOT))
    except (ReleaseMeasurementError, FileNotFoundError) as exc:
        print(exc, file=sys.stderr)
        return 2
    return RcReceiptPresenter.render_and_save(receipt, Path(args.output) if args.output else None, args.json)


if __name__ == "__main__":
    sys.exit(main())
