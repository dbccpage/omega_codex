"""Unit tests for wdp.discrete_gauge_and_topology: noise thickening, Meron syndromes, and RP^2."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.cochains import FiniteComplex
from wdp.discrete_gauge_and_topology import (
    ThickenedVerdict,
    classify_thickened_affine,
    edge_sign_gauge_transport,
    lggr_quotient_verdict,
    meron_plaquette_syndrome_recovery,
    rp2_torsion_witness,
    toric_star_syndrome_sum,
)


def test_classify_thickened_affine():
    c0 = Fraction(0, 1)
    c1 = Fraction(1, 1)
    eps = Fraction(1, 4)

    # Margin 0: <= 0 + 1/4 = 1/4 and < 1 - 1/4 = 3/4
    assert classify_thickened_affine(c0, c1, eps, Fraction(1, 5)) == ThickenedVerdict.DECIDE_0
    assert classify_thickened_affine(c0, c1, eps, Fraction(0, 1)) == ThickenedVerdict.DECIDE_0

    # Margin 1: >= 3/4 and > 1/4
    assert classify_thickened_affine(c0, c1, eps, Fraction(4, 5)) == ThickenedVerdict.DECIDE_1
    assert classify_thickened_affine(c0, c1, eps, Fraction(1, 1)) == ThickenedVerdict.DECIDE_1

    # Overlap / Ambiguity zone: eps = 3/5 -> overlap [2/5, 3/5]
    eps_overlap = Fraction(3, 5)
    # y = 1/2 lies in [2/5, 3/5]
    assert classify_thickened_affine(c0, c1, eps_overlap, Fraction(1, 2)) == ThickenedVerdict.ABSTAIN_NO_RULE


def test_meron_plaquette_syndrome_recovery():
    # 4 plaquettes: single bond flip between plaquette 1 and 2
    syndromes = (0, 1, 1, 0)
    bonds = meron_plaquette_syndrome_recovery(syndromes)
    assert bonds == (1,)

    # Zero syndromes: no flip
    assert meron_plaquette_syndrome_recovery((0, 0, 0, 0)) == ()

    # Non-adjacent syndromes: not a single bond flip
    assert meron_plaquette_syndrome_recovery((1, 0, 1, 0)) == ()


def test_toric_star_syndrome_sum():
    assert toric_star_syndrome_sum([1, 0, 1, 0]) == 0
    assert toric_star_syndrome_sum([1, 1, 1, 1]) == 0
    assert toric_star_syndrome_sum([1, 0, 0, 0]) == 1


def test_edge_sign_gauge_transport(triangle_complex):
    delta = (Fraction(1, 1), Fraction(2, 1), Fraction(3, 1))
    sigma = (1, -1, 1)

    t_delta, _ = edge_sign_gauge_transport(triangle_complex, delta, sigma)
    assert t_delta == (Fraction(1, 1), Fraction(-2, 1), Fraction(3, 1))


def test_lggr_quotient_verdict():
    assert lggr_quotient_verdict(0, 0) is True
    assert lggr_quotient_verdict(Fraction(1, 1), 0) is False
    assert lggr_quotient_verdict(0, Fraction(1, 1)) is False


def test_rp2_torsion_witness():
    w = rp2_torsion_witness()
    assert w["has_2torsion_gap"] is True
    assert w["rational_repair_cost"] == Fraction(1, 2)
    assert w["integral_repair_floor"] == Fraction(1, 1)
