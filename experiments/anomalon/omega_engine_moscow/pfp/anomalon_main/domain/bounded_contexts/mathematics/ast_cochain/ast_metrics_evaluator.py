"""Fail-closed functional evaluation boundary for AST dependency complexes.

AuthorityEffect: None.

PHI and GAMMA2 values require an adapter backed by ``omega_functional``
before a report is emitted; every entry point here refuses.
"""

from __future__ import annotations

from typing import Any

from omega_engine_pfp.functional_boundary import require_rust_functional

from .ast_dependency_complex import DependencyComplex
from .ast_models import ASTEvaluationReport


def gamma2(d1: Any, h: Any, tolerance: Any = None) -> None:
    """Legacy entry point retained to refuse off-boundary GAMMA2 computation."""
    require_rust_functional("ast_metrics_evaluator.gamma2")


def solve_phi(B: Any, omega: Any, weights: Any = None) -> None:
    """Legacy entry point retained to refuse off-boundary PHI computation."""
    require_rust_functional("ast_metrics_evaluator.solve_phi")


class ASTMetricsEvaluator:
    """Refuse named functional values until a Rust-backed adapter is wired."""

    def __init__(self, tolerance: Any = None):
        self.tolerance = tolerance

    def evaluate(self, complex_: DependencyComplex) -> ASTEvaluationReport:
        require_rust_functional("ASTMetricsEvaluator.evaluate")

    @staticmethod
    def empty_report() -> ASTEvaluationReport:
        require_rust_functional("ASTMetricsEvaluator.empty_report")
