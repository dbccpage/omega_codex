"""Unit tests for wdp.obstruction: exact LP, quotient certificates, and diagnostic trichotomy."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.cochains import FiniteComplex
from wdp.core import Accepted, RefusalCode, Refused
from wdp.obstruction import (
    DiagnosticClass,
    classify_signature,
    compute_obstruction_signature,
    exact_quotient_l1,
    solve_standard_lp,
    verify_quotient_certificate,
    verify_standard_lp,
)


def test_solve_standard_lp_simple():
    # min x1 + 2 x2 s.t. x1 + x2 = 1, x1, x2 >= 0
    costs = [1, 2]
    matrix = [[1, 1]]
    rhs = [1]
    res = solve_standard_lp(costs, matrix, rhs)
    assert isinstance(res, Accepted)
    sol = res.value
    assert sol.primal == (Fraction(1, 1), Fraction(0, 1))
    assert sol.value == Fraction(1, 1)
    assert verify_standard_lp(costs, matrix, rhs, sol) is True


def test_exact_quotient_l1_coboundary(triangle_complex):
    # Cochain that is an exact coboundary: d0 of f=(0, 2, 5)
    # Edge (0, 1): f(1) - f(0) = 2
    # Edge (1, 2): f(2) - f(1) = 3
    # Edge (0, 2): f(2) - f(0) = 5
    cochain = (Fraction(2, 1), Fraction(3, 1), Fraction(5, 1))
    cert_outcome = exact_quotient_l1(triangle_complex, cochain)
    assert isinstance(cert_outcome, Accepted)
    cert = cert_outcome.value

    # Quotient seminorm must be 0
    assert cert.value == Fraction(0, 1)
    # Verification of certificate passes
    v_res = verify_quotient_certificate(cert)
    assert isinstance(v_res, Accepted)


def test_exact_quotient_l1_non_exact(triangle_complex):
    # Cochain with non-zero residual: e.g. elementary cycle
    # (0, 1) = 1, (1, 2) = 1, (0, 2) = -1 (circulation of 3 around triangle)
    cochain = (Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1))
    cert_outcome = exact_quotient_l1(triangle_complex, cochain)
    assert isinstance(cert_outcome, Accepted)
    cert = cert_outcome.value

    # Residual seminorm is strictly positive
    assert cert.value > 0
    # Certificate verifies cleanly
    v_res = verify_quotient_certificate(cert)
    assert isinstance(v_res, Accepted)


def test_diagnostic_trichotomy_classification():
    # ExactClass: phi=0, gamma=0
    assert classify_signature(0, 0) == DiagnosticClass.EXACT_CLASS

    # ClosedResidual: phi>0, gamma=0
    assert classify_signature(Fraction(3, 2), 0) == DiagnosticClass.CLOSED_RESIDUAL

    # ActiveClosureFailure: phi>0, gamma>0
    assert classify_signature(Fraction(1, 1), Fraction(2, 1)) == DiagnosticClass.ACTIVE_CLOSURE_FAILURE

    # Fourth quadrant is obstructed
    with pytest.raises(ValueError, match="Fourth quadrant .* is mathematically obstructed"):
        classify_signature(0, Fraction(1, 1))


def test_compute_obstruction_signature(triangle_complex):
    # Non-exact cochain
    cochain = (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1))
    sig_res = compute_obstruction_signature(triangle_complex, cochain)
    assert isinstance(sig_res, Accepted)
    sig = sig_res.value

    assert sig.phi1 >= 0
    assert sig.gamma2 >= 0
    assert sig.diagnostic_class in (
        DiagnosticClass.EXACT_CLASS,
        DiagnosticClass.CLOSED_RESIDUAL,
        DiagnosticClass.ACTIVE_CLOSURE_FAILURE,
    )
