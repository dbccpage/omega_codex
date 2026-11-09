"""Unit tests for po.dual_certifier (exact simplex, zero gap, trichotomy)."""

from fractions import Fraction
import pytest

from po.dual_certifier import (
    DiagnosticTrichotomy,
    classify_diagnostic_trichotomy,
    solve_exact_l1_lp,
    solve_projection_obstruction,
    verify_dual_witness_certificate,
)
from po.simplicial import SimplicialComplex


def test_exact_simplex_standard_lp() -> None:
    # min ||b - M gamma||_1 where M = [[1], [1]], b = [2, 0]
    # At gamma = 1, ||[2-1, 0-1]||_1 = 1 + 1 = 2
    # At gamma = 0, ||[2, 0]||_1 = 2
    primal, dual, gamma_opt, y_opt, iters = solve_exact_l1_lp(
        m_rows=[[1], [1]],
        b_vals=[2, 0],
    )
    assert primal == Fraction(2)
    assert dual == Fraction(2)
    assert primal - dual == 0
    assert len(gamma_opt) == 1
    assert len(y_opt) == 2


def test_degree1_dual_witness_triangle() -> None:
    tri = SimplicialComplex.unfilled_triangle()
    d0 = tri.coboundary_matrix(0)
    # Circulation cochain around cycle: (1, 1, -1)
    cochain = [Fraction(1), Fraction(1), Fraction(-1)]
    outcome = solve_projection_obstruction(d0, cochain)
    assert outcome.is_ok is True
    cert = outcome.value
    assert cert.is_zero_gap is True
    assert cert.duality_gap == 0
    assert cert.is_cocycle_certified is True
    assert cert.is_subgradient_certified is True

    # Verify certificate honestly
    verif = verify_dual_witness_certificate(cert, d0, cochain)
    assert verif.is_ok is True
    assert verif.value is True


def test_diagnostic_trichotomy_classification() -> None:
    tri = SimplicialComplex.triangle()
    d0 = tri.coboundary_matrix(0)
    d1 = tri.coboundary_matrix(1)

    # 1. Exact coboundary: H = d0 * (1, 2, 0)
    exact_h = d0.matvec([1, 2, 0])
    cert_exact = solve_projection_obstruction(d0, exact_h).value
    assert classify_diagnostic_trichotomy(cert_exact, d1) == DiagnosticTrichotomy.EXACT_CLASS

    # 2. Non-trivial cycle on unfilled triangle: H is closed but not exact
    unfilled = SimplicialComplex.unfilled_triangle()
    d0_unf = unfilled.coboundary_matrix(0)
    d1_unf = unfilled.coboundary_matrix(1)  # 0 rows
    cycle_h = [1, 1, -1]
    cert_cycle = solve_projection_obstruction(d0_unf, cycle_h).value
    assert classify_diagnostic_trichotomy(cert_cycle, d1_unf) == DiagnosticTrichotomy.CLOSED_RESIDUAL
