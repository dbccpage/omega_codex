"""Tests for Sovereign Rust Bridge and Exact Rational Fallbacks."""

from fractions import Fraction

import pytest

from anomalon.omega_engine.research_papers.infrastructure.rust_bridge.crate_client import (
    NativeSolverUnavailableError,
    SovereignRustClient,
)
from anomalon.omega_engine.research_papers.infrastructure.rust_bridge.fallback_evaluator import (
    ExactRationalFallbackEvaluator,
)


def test_bareiss_exact_rank() -> None:
    # Full rank 3x3
    m_full = [
        [Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)],
        [Fraction(0, 1), Fraction(1, 1), Fraction(4, 1)],
        [Fraction(5, 1), Fraction(6, 1), Fraction(0, 1)],
    ]
    rank = ExactRationalFallbackEvaluator.compute_exact_rank(m_full)
    assert rank == 3

    # Rank-deficient 3x3 (row 3 = row 1 + row 2)
    m_def = [
        [Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)],
        [Fraction(4, 1), Fraction(5, 1), Fraction(6, 1)],
        [Fraction(5, 1), Fraction(7, 1), Fraction(9, 1)],
    ]
    rank_def = ExactRationalFallbackEvaluator.compute_exact_rank(m_def)
    assert rank_def == 2


def test_simplicial_betti_numbers() -> None:
    # Single triangle with 3 vertices and 3 edges (a cycle: b_0=1, b_1=1)
    triangle_edges = [("A", "B"), ("B", "C"), ("C", "A")]
    b_0, b_1 = ExactRationalFallbackEvaluator.compute_betti_numbers(triangle_edges)
    assert b_0 == 1
    assert b_1 == 1

    # Tree with 3 vertices and 2 edges (no cycles: b_0=1, b_1=0)
    tree_edges = [("A", "B"), ("B", "C")]
    b_0_t, b_1_t = ExactRationalFallbackEvaluator.compute_betti_numbers(tree_edges)
    assert b_0_t == 1
    assert b_1_t == 0


def test_sovereign_rust_client_delegation() -> None:
    # 1. By default, client fails closed under I_silent_fallback when native solver binary is unavailable
    client = SovereignRustClient()
    m = [
        [Fraction(2, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(3, 1)],
    ]
    with pytest.raises(NativeSolverUnavailableError, match="Fail-closed under I_silent_fallback"):
        client.compute_exact_rank(m)

    with pytest.raises(NativeSolverUnavailableError, match="Fail-closed under I_silent_fallback"):
        client.solve_l1_dual_witness(m, [Fraction(1, 1), Fraction(1, 1)])

    with pytest.raises(NativeSolverUnavailableError, match="Fail-closed under I_silent_fallback"):
        client.compute_betti_numbers([("A", "B")])

    # 2. When explicitly requested in legacy diagnostic mode, fallback evaluator is permitted
    client_diag = SovereignRustClient(legacy_diagnostic_mode=True)
    assert client_diag.compute_exact_rank(m) == 2

    # Also supports method-level explicit legacy_diagnostic_mode flag
    assert client.compute_exact_rank(m, legacy_diagnostic_mode=True) == 2

    # L1 dual witness in legacy diagnostic mode
    primal, dual, cost, dual_val = client_diag.solve_l1_dual_witness(
        m, [Fraction(1, 1), Fraction(1, 1)]
    )
    assert len(primal) == 2
    assert len(dual) == 2
    assert cost == dual_val
