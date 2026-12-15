"""Finite-Lambda ledger GTOC/GTLA adapter (Rust: ``omega_pipelines::finite_lambda_adapter``).

Schema tags mirror the Rust wire names under the ``omega_pipelines`` crate.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List

from .gtoc_gtla import GtocExactInput, GtocGtlaEvaluation, evaluate_exact

SCHEMA_V1 = "omega_pipelines::finite_lambda_ledger::v1"
CHECKER = "omega_pipelines::finite_lambda_ledger"


@dataclass
class FiniteLambdaPoint:
    phi1: int
    gamma2: int


@dataclass
class FiniteLambdaLedgerView:
    """Python view of a finite lambda ledger for adapter intake."""

    points: List[FiniteLambdaPoint]
    carrier_manifest: bytes
    evidence_manifest: bytes
    namespace: str = CHECKER


def evaluate_finite_lambda_ledger(ledger: FiniteLambdaLedgerView) -> GtocGtlaEvaluation:
    """Route a finite-lambda ledger through the shared exact evaluator seam."""
    inp = GtocExactInput(
        carrier_manifest=ledger.carrier_manifest,
        evidence_manifest=ledger.evidence_manifest,
        namespace=ledger.namespace,
        extras={
            "schema": SCHEMA_V1,
            "points": [{"phi1": p.phi1, "gamma2": p.gamma2} for p in ledger.points],
        },
    )
    result = evaluate_exact(inp)
    result.details["schema"] = SCHEMA_V1
    return result


__all__ = [
    "SCHEMA_V1",
    "CHECKER",
    "FiniteLambdaPoint",
    "FiniteLambdaLedgerView",
    "evaluate_finite_lambda_ledger",
]
