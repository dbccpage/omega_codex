"""E2E Tier 2: Boundary conditions and corner cases across WDP mechanics."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp import (
    FiniteComplex,
    RefusalCode,
    Refused,
    ThickenedVerdict,
    all_pairs_count,
    classify_thickened_affine,
    complete_graph_cycle_rank,
    d0_adjoint,
    detect_sharp_horizon_collision,
    exact_quotient_l1,
)


def test_empty_complex_boundary():
    empty = FiniteComplex(vertices=(), edges=())
    assert d0_adjoint(empty, ()) == ()
    cert = exact_quotient_l1(empty, ()).value
    assert cert.value == 0
    assert cert.residual == ()


def test_single_vertex_complex():
    single = FiniteComplex(vertices=(0,), edges=())
    assert d0_adjoint(single, ()) == (Fraction(0, 1),)
    cert = exact_quotient_l1(single, ()).value
    assert cert.value == 0


def test_invalid_negative_weight_refusal(triangle_complex):
    # Negative weight on edge
    cochain = (1, 1, 1)
    neg_weights = (1, -1, 1)
    res = exact_quotient_l1(triangle_complex, cochain, neg_weights)
    assert isinstance(res, Refused)
    assert res.code == RefusalCode.INVALID_INPUT


def test_thickening_exact_boundary_thresholds():
    c0 = Fraction(0, 1)
    c1 = Fraction(2, 1)
    eps = Fraction(1, 2)
    # Boundaries: c0 + eps = 1/2, c1 - eps = 3/2

    # Exactly at c0 + eps: 1/2 <= 1/2 and 1/2 < 3/2 -> DECIDE_0
    assert classify_thickened_affine(c0, c1, eps, Fraction(1, 2)) == ThickenedVerdict.DECIDE_0

    # Exactly at c1 - eps: 3/2 >= 3/2 and 3/2 > 1/2 -> DECIDE_1
    assert classify_thickened_affine(c0, c1, eps, Fraction(3, 2)) == ThickenedVerdict.DECIDE_1

    # In between: 1.0 -> not <= 1/2 and not >= 3/2 -> ABSTAIN_NO_RULE
    assert classify_thickened_affine(c0, c1, eps, Fraction(1, 1)) == ThickenedVerdict.ABSTAIN_NO_RULE


def test_horizon_h1_collision():
    col = detect_sharp_horizon_collision(h=1)
    assert col["collision_horizon"] == 3
    assert col["sharp_collision_confirmed"] is True


def test_canonical_chapters_boundary_conditions():
    """Verify extreme boundary conditions across canonical chapter mechanics."""
    from wdp.canonical_chapters import evaluate_canonical_chapter
    from wdp.chapters.ch07_duration_clocks import duration_sum
    from wdp.chapters.ch10_layered_observer import grammar_resolution_bound
    from wdp.chapters.ch13_measurement_extension import compose_affine_calibrations

    # 1. Out-of-range canonical chapter requests fail closed
    res_zero = evaluate_canonical_chapter(0)
    assert not res_zero.is_ok
    assert isinstance(res_zero, Refused)
    assert res_zero.code == RefusalCode.SCOPE_VIOLATION

    res_overflow = evaluate_canonical_chapter(23)
    assert not res_overflow.is_ok
    assert isinstance(res_overflow, Refused)
    assert res_overflow.code == RefusalCode.SCOPE_VIOLATION

    # 2. Zero-step duration sum is exactly zero
    assert duration_sum(()) == Fraction(0, 1)

    # 3. Single-stage calibration with zero initial and stage error
    stages = [(Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))]
    x_out, r_out = compose_affine_calibrations(stages, Fraction(5, 1), Fraction(0, 1))
    assert x_out == Fraction(5, 1)
    assert r_out == Fraction(0, 1)

    # 4. Trivial 1-element grammar pigeonhole collision
    classes = ("c1", "c2")
    report_map = {"c1": "g1", "c2": "g1"}
    grammar = ("g1",)
    bound = grammar_resolution_bound(classes, report_map, grammar)
    assert bound["pigeonhole_collision_detected"] is True
    assert bound["visible_reports_count"] == 1
