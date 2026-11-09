"""Unit tests for wdp.quantum_foundations: Born nonselection, 2-adic Hadamard, and Pythagorean bridge."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.core import GaussianRational
from wdp.quantum_foundations import (
    born_affine_readout,
    orthogonal_complex_structures_q2,
    pythagorean_phase_unit,
    pythagorean_power_mod5,
    verify_2adic_hadamard_obstruction,
    verify_born_nonselection,
    verify_replica_l1_vs_l2sq_additivity,
)


def test_born_rule_nonselection():
    res = verify_born_nonselection()
    assert res["standard_repeatable"] is True
    assert res["p_standard_born"] == 1
    assert res["p_deformed_half"] == Fraction(3, 4)
    assert res["deformed_nonselection"] is True


def test_2adic_hadamard_obstruction():
    # 2 a^2 != b^2 for all nonzero integers
    assert verify_2adic_hadamard_obstruction(1, 1) is True   # 2 != 1
    assert verify_2adic_hadamard_obstruction(5, 7) is True   # 50 != 49
    assert verify_2adic_hadamard_obstruction(10, 14) is True # 200 != 196
    assert verify_2adic_hadamard_obstruction(12, 17) is True # 288 != 289
    assert verify_2adic_hadamard_obstruction(0, 5) is False


def test_pythagorean_phase_unit_and_infinite_order():
    u = pythagorean_phase_unit()
    assert u.re == Fraction(3, 5)
    assert u.im == Fraction(4, 5)
    assert u.norm_sq() == Fraction(1, 1)

    # Inductive mod 5 check: (3 + 4i)^n = 3 + 4i mod 5 for all n
    for n in range(1, 10):
        re, im = pythagorean_power_mod5(n)
        assert (re, im) == (3, 4)
        assert (re, im) != (1, 0)  # Never 1 mod 5!


def test_orthogonal_complex_structures_q2():
    j_pos, j_neg = orthogonal_complex_structures_q2()

    # J^2 = -I
    # j_pos: [[0, -1], [1, 0]]
    j2 = (
        (j_pos[0][0]*j_pos[0][0] + j_pos[0][1]*j_pos[1][0], j_pos[0][0]*j_pos[0][1] + j_pos[0][1]*j_pos[1][1]),
        (j_pos[1][0]*j_pos[0][0] + j_pos[1][1]*j_pos[1][0], j_pos[1][0]*j_pos[0][1] + j_pos[1][1]*j_pos[1][1]),
    )
    assert j2 == ((Fraction(-1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(-1, 1)))


def test_replica_l1_vs_l2sq_additivity():
    rep = verify_replica_l1_vs_l2sq_additivity()
    assert rep["l1_disjoint_additive"] is True
    assert rep["l2sq_disjoint_additive"] is True
    assert rep["l1_degree_one_homogeneous"] is True
    assert rep["l2sq_fails_degree_one"] is True
