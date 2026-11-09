"""End-to-end tests for PO-000 full lifecycle: initial state -> residual -> cochain -> dual certificate."""

from fractions import Fraction
import pytest

from po.caqd import trapezoidal_defect_bound
from po.dual_certifier import (
    DiagnosticTrichotomy,
    classify_diagnostic_trichotomy,
    solve_projection_obstruction,
    verify_dual_witness_certificate,
)
from po.simplicial import SimplicialComplex


def test_po000_full_lifecycle() -> None:
    # 1. Complex definition: 3-edge cycle
    c3 = SimplicialComplex.cycle(3)
    d0 = c3.coboundary_matrix(0)
    d1 = c3.coboundary_matrix(1)

    # 2. Extract edge residuals from short-time evolution
    residuals = [Fraction(1), Fraction(1), Fraction(-1)]

    # 3. Solve obstruction distance Phi_1
    outcome = solve_projection_obstruction(d0, residuals)
    assert outcome.is_ok is True
    cert = outcome.value

    # 4. Assert zero duality gap
    assert cert.duality_gap == 0
    assert cert.primal_value == cert.dual_value

    # 5. Verify certificate
    verif = verify_dual_witness_certificate(cert, d0, residuals)
    assert verif.is_ok is True

    # 6. Classify status
    status = classify_diagnostic_trichotomy(cert, d1)
    assert status == DiagnosticTrichotomy.CLOSED_RESIDUAL

    # 7. Compute short-time defect bound
    times = [Fraction(0), Fraction(1, 10), Fraction(2, 10)]
    rates = [[residuals[0], residuals[1], abs(residuals[2])] for _ in range(3)]
    bound = trapezoidal_defect_bound(rates, times, op_norm=Fraction(1))
    assert bound > 0
