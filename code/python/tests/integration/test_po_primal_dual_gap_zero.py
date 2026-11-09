"""Integration tests verifying exact zero duality gap across varied topological complexes."""

from fractions import Fraction
import pytest

from po.dual_certifier import (
    solve_projection_obstruction,
    verify_dual_witness_certificate,
)
from po.simplicial import SimplicialComplex


def test_triangle_zero_duality_gap() -> None:
    unfilled = SimplicialComplex.unfilled_triangle()
    d0 = unfilled.coboundary_matrix(0)
    for cochain in ([1, 2, 3], [5, -2, 4], [0, 1, 0]):
        cert_out = solve_projection_obstruction(d0, cochain)
        assert cert_out.is_ok is True
        cert = cert_out.value
        assert cert.duality_gap == 0
        assert cert.is_zero_gap is True
        verif = verify_dual_witness_certificate(cert, d0, cochain)
        assert verif.is_ok is True


def test_cycle_c4_zero_duality_gap() -> None:
    c4 = SimplicialComplex.cycle(4)
    d0 = c4.coboundary_matrix(0)
    cochain = [Fraction(1), Fraction(-1), Fraction(2), Fraction(-2)]
    weights = [Fraction(2), Fraction(1), Fraction(3), Fraction(1)]

    cert_out = solve_projection_obstruction(d0, cochain, weights)
    assert cert_out.is_ok is True
    cert = cert_out.value
    assert cert.duality_gap == 0
    assert cert.is_zero_gap is True
    verif = verify_dual_witness_certificate(cert, d0, cochain)
    assert verif.is_ok is True


def test_tetrahedron_degree2_zero_duality_gap() -> None:
    tet = SimplicialComplex.tetrahedron()
    d1 = tet.coboundary_matrix(1)
    cochain = [Fraction(1) for _ in range(d1.rows)]

    cert_out = solve_projection_obstruction(d1, cochain)
    assert cert_out.is_ok is True
    cert = cert_out.value
    assert cert.duality_gap == 0
    assert cert.is_zero_gap is True
    verif = verify_dual_witness_certificate(cert, d1, cochain)
    assert verif.is_ok is True
