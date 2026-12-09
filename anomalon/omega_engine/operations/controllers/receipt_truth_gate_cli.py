"""Optional manual receipt diagnostics; the automatic legacy route is retired.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/controllers (EPIC-OE-OECICD)
Claim: urn:omega:operations:controllers:receipt_truth_gate_cli:v1
Scope fence: Manual execution_receipt.yaml diagnostics controller; creates no execution authority.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path
from typing import Sequence

from anomalon.omega_engine.operations.infrastructure.cicd.lean_target_measurement import (
    LeanTargetMeasurementAdapter,
)
from anomalon.omega_engine.operations.use_cases.cicd.receipt_truth_gate import repo_root
from anomalon.omega_engine.operations.use_cases.cicd.truth_gate import (
    ConsistencyChecker,
    ReceiptTruthGate,
    ResolvabilityChecker,
    RoadmapChecker,
)


def build_gate() -> ReceiptTruthGate:
    """Bind the receipt-truth use case to its production filesystem adapter."""
    return ReceiptTruthGate(
        consistency_checker=ConsistencyChecker(),
        resolvability_checker=ResolvabilityChecker(LeanTargetMeasurementAdapter()),
        roadmap_checker=RoadmapChecker(),
    )


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--path", default=None, help="explicit directory for optional manual diagnostics")
    parser.add_argument("--strict", action="store_true", help="fail on dangling references")
    args = parser.parse_args(argv)
    if not args.path:
        print("error: automatic receipt route retired; supply --path for optional manual diagnostics.", file=sys.stderr)
        return 2
    root = repo_root()
    receipts = sorted(Path(args.path).rglob("execution_receipt.yaml"))
    if not receipts:
        print("error: no execution_receipt.yaml found -- nothing to check.", file=sys.stderr)
        return 2
    summary, _ = build_gate().run_check(root, receipts)
    print(f"receipt_truth_gate: {summary.total_receipts} receipt file(s) inspected")
    for finding in (*summary.contradictions, *summary.dangling):
        print(f"\n{finding}")
    failed = list(summary.contradictions) + (list(summary.dangling) if args.strict else [])
    if not args.strict and summary.dangling:
        verdict = "FAIL" if failed else "ADVISORY"
        print(f"\n{verdict}: {len(failed)} blocking finding(s); {len(summary.dangling)} advisory finding(s).")
    else:
        print(f"\n{'FAIL' if failed else 'PASS'}: {len(failed)} finding(s).")
    return int(bool(failed))


if __name__ == "__main__":
    raise SystemExit(main())
