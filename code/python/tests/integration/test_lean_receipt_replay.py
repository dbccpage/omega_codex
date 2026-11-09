"""Integration tests replaying mathematical invariants formalized across Lean 4 batches 2-8."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import pytest

from wdp.cochains import FiniteComplex, check_nilpotence_d1_d0, check_nilpotence_d2_d1, complete_graph_cycle_rank
from wdp.core import GaussianRational
from wdp.genesis_and_sn import all_pairs_count, realify_2x2
from wdp.obstruction import DiagnosticClass, classify_signature, compute_obstruction_signature
from wdp.quantum_foundations import pythagorean_phase_unit, pythagorean_power_mod5


def test_batch2_lean_invariants(triangle_complex, tetrahedron_complex):
    # TFQ-0549: d2 o d1 = 0 on tetrahedron
    assert check_nilpotence_d2_d1(tetrahedron_complex) is True

    # TFQ-0547: Trichotomy classes
    assert classify_signature(0, 0) == DiagnosticClass.EXACT_CLASS
    assert classify_signature(1, 0) == DiagnosticClass.CLOSED_RESIDUAL
    assert classify_signature(1, 1) == DiagnosticClass.ACTIVE_CLOSURE_FAILURE


def test_batch3_batch4_lean_invariants():
    # TFQ-1026: Pythagorean phase unit norm and infinite cyclic group mod 5
    u = pythagorean_phase_unit()
    assert u.norm_sq() == Fraction(1, 1)

    for n in range(1, 15):
        re, im = pythagorean_power_mod5(n)
        assert (re, im) == (3, 4)
        assert (re, im) != (1, 0)


def test_batch7_batch8_lean_invariants():
    # TFQ-0451: all pairs count
    for n in range(1, 8):
        assert all_pairs_count(n) == n * (n - 1) // 2

    # TFQ-0516: complete graph cycle rank
    for n in range(2, 8):
        assert complete_graph_cycle_rank(n) == (n - 1) * (n - 2) // 2

    # TFQ-1027: 2x2 realification trace balance
    # tr_R(R(A)) = 2 * Re(tr(A))
    diag1 = GaussianRational.from_parts(Fraction(3, 2), Fraction(7, 4))
    diag2 = GaussianRational.from_parts(Fraction(-1, 3), Fraction(5, 6))
    zero = GaussianRational.from_parts(0, 0)
    a = ((diag1, zero), (zero, diag2))
    r4 = realify_2x2(a)
    tr_r = r4[0][0] + r4[1][1] + r4[2][2] + r4[3][3]
    expected_tr = Fraction(2, 1) * (diag1.re + diag2.re)
    assert tr_r == expected_tr
