"""Tests for analyze_composition behavioral port (LGGR G1–G3 rates)."""

from __future__ import annotations

from omega_epk.composition import (
    CompositionRecord,
    analyze_composition,
    g3_evaluator_factorizes,
)


def test_analyze_clean_composition():
    comps = [
        CompositionRecord("c1", "L", "R", "b0", composed_cost=3.0, delta_eval=0),
        CompositionRecord("c2", "L2", "R2", "b0", composed_cost=5.0, delta_eval=0),
    ]
    report = analyze_composition(
        comps, [1.0, 2.0], [2.0, 3.0], allowed_boundary_states=["b0"], beta=1.0
    )
    assert report.n == 2
    assert report.g3_factorization_rate == 1.0
    assert report.g2_action_additive_rate == 1.0
    assert report.boundary_in_slice_rate == 1.0
    assert report.evaluator_residual == 0.0


def test_analyze_detects_g3_defect():
    comps = [
        CompositionRecord("c1", "L", "R", "b0", composed_cost=3.0, delta_eval=-1),
    ]
    report = analyze_composition(comps, [1.0], [2.0], allowed_boundary_states=["b0"])
    assert report.g3_factorization_rate == 0.0
    assert report.evaluator_residual != 0.0
    assert not g3_evaluator_factorizes(comps[0])
