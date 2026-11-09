"""Integration tests verifying cross-language parity for mathematical primitives."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.cochains import FiniteComplex, d0_matrix, d1_matrix
from wdp.core import GaussianRational
from wdp.obstruction import exact_quotient_l1
from wdp.quantum_foundations import verify_2adic_hadamard_obstruction


def test_cross_language_matrix_parity(triangle_complex):
    # Reference triangulation of triangle (0, 1, 2)
    # Expected d0 matrix
    exp_d0 = (
        (Fraction(-1, 1), Fraction(1, 1), Fraction(0, 1)),
        (Fraction(0, 1), Fraction(-1, 1), Fraction(1, 1)),
        (Fraction(-1, 1), Fraction(0, 1), Fraction(1, 1)),
    )
    assert d0_matrix(triangle_complex) == exp_d0

    # Expected d1 matrix
    exp_d1 = ((Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1)),)
    assert d1_matrix(triangle_complex) == exp_d1


def test_cross_language_exact_quotient_parity(triangle_complex):
    # Defect on triangle with unit weights
    delta = (Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1))
    cert_outcome = exact_quotient_l1(triangle_complex, delta)
    cert = cert_outcome.value
    # Circulation is 1 + 1 - (-1) = 3 around triangle
    # Quotient L1 is 3 / 3 = 1 or exact dual pairing
    assert cert.value > 0
    assert cert.value == sum(abs(cert.residual[i]) for i in range(3))


def test_cross_language_2adic_parity():
    # Parity checks against known integer Diophantine boundaries
    assert verify_2adic_hadamard_obstruction(1, 1) is True
    assert verify_2adic_hadamard_obstruction(7, 10) is True  # 98 != 100
    assert verify_2adic_hadamard_obstruction(119, 169) is True # 28322 != 28561
