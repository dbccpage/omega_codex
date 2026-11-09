"""Mutation / adversarial tests asserting fail-closed rejection of tampered certificates."""

from dataclasses import replace
from fractions import Fraction
import pytest

from po.dual_certifier import (
    solve_projection_obstruction,
    verify_dual_witness_certificate,
)
from po.simplicial import SimplicialComplex


def test_adversarial_certificate_tampering() -> None:
    unfilled = SimplicialComplex.unfilled_triangle()
    d0 = unfilled.coboundary_matrix(0)
    cochain = [Fraction(1), Fraction(1), Fraction(-1)]
    cert = solve_projection_obstruction(d0, cochain).value

    # 1. Tamper primal value
    tampered_primal = replace(cert, primal_value=cert.primal_value + Fraction(1))
    res1 = verify_dual_witness_certificate(tampered_primal, d0, cochain)
    assert res1.is_ok is False
    assert res1.code.value == "CERTIFICATE_MISMATCH"

    # 2. Tamper residual vector
    tampered_r = replace(cert, optimal_residual_r=(Fraction(99), cert.optimal_residual_r[1], cert.optimal_residual_r[2]))
    res2 = verify_dual_witness_certificate(tampered_r, d0, cochain)
    assert res2.is_ok is False
    assert res2.code.value == "CERTIFICATE_MISMATCH"

    # 3. Tamper dual variable to violate subgradient bound
    tampered_y = replace(cert, dual_witness_y=(Fraction(100), cert.dual_witness_y[1], cert.dual_witness_y[2]))
    res3 = verify_dual_witness_certificate(tampered_y, d0, cochain)
    assert res3.is_ok is False
    assert res3.code.value == "CERTIFICATE_MISMATCH"
