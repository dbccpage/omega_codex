"""Unit tests for Milestone 3 (F7, F8, F9): Conformal-to-Metric Terms Descent.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction

import pytest

from gr_l1.domain.regge.conformal_descent import (
    ActiveObstruction,
    CausalCharacter,
    ConformalEdgeTable,
    DimensionalSignature,
    ExternalScaleTerms,
    ObservableKind,
    Terms,
    cayley_menger_det,
    classify_observable_descent,
    hinge_dihedral_cos_sq_invariant,
    kasner_pinch_continuation,
    simplex_squared_volume,
)
from gr_l1.domain.regge.kasner import (
    build_kasner_simplicial_table,
    curved_vacuum_test,
    evaluate_kasner_vacuum_jet,
)
from gr_l1.domain.regge.kasner import (
    kasner_pinch_continuation as kasner_pinch_reexport,
)
from gr_l1.domain.result import Err, Ok


def _lorentzian_aniso_table() -> ConformalEdgeTable:
    edges = {
        (0, 1): Fraction(-1),
        (0, 2): Fraction(4),
        (0, 3): Fraction(4),
        (0, 4): Fraction(1),
        (1, 2): Fraction(3),
        (1, 3): Fraction(3),
        (1, 4): Fraction(0),
        (2, 3): Fraction(8),
        (2, 4): Fraction(5),
        (3, 4): Fraction(5),
    }
    res = ConformalEdgeTable.from_edge_squares(edges, ((0, 1, 2, 3, 4),))
    assert isinstance(res, Ok)
    return res.value


def test_conformal_edge_table_global_rescaling_and_zero_rel_equivalence() -> None:
    base_res = ConformalEdgeTable.from_edge_squares(
        {
            (0, 1): Fraction(-2),
            (0, 2): Fraction(1),
            (1, 2): Fraction(0),
            (0, 3): Fraction(4),
            (1, 3): Fraction(2),
            (2, 3): Fraction(3),
        }
    )
    assert isinstance(base_res, Ok)
    base = base_res.value
    cones = base.causal_cones()
    assert cones[(0, 1)] is CausalCharacter.TIMELIKE
    assert cones[(1, 2)] is CausalCharacter.NULL
    assert cones[(0, 2)] is CausalCharacter.SPACELIKE

    scaled_res = base.rescale(Fraction(7, 3))
    assert isinstance(scaled_res, Ok)
    scaled = scaled_res.value
    assert scaled.causal_cones() == cones
    assert base.projective_ratio((0, 1), (0, 2)) == Ok(Fraction(-2))
    assert scaled.projective_ratio((0, 1), (0, 2)) == Ok(Fraction(-2))
    assert base.zero_rel(base) == Ok(True)
    assert base.zero_rel(scaled) == Ok(True)
    assert scaled.zero_rel(base) == Ok(True)

    # Row 5 ruler-loss quotient: (2, 1) vs (6, 3) equivalent; (5, 1) distinct.
    pair_a = ConformalEdgeTable.from_edge_squares({(0, 1): 2, (0, 2): 1})
    pair_b = ConformalEdgeTable.from_edge_squares({(0, 1): 6, (0, 2): 3})
    pair_c = ConformalEdgeTable.from_edge_squares({(0, 1): 5, (0, 2): 1})
    assert isinstance(pair_a, Ok) and isinstance(pair_b, Ok) and isinstance(pair_c, Ok)
    assert pair_a.value.zero_rel(pair_b.value) == Ok(True)
    assert pair_a.value.projective_ratio((0, 1), (0, 2)) == Ok(Fraction(2))
    assert pair_b.value.projective_ratio((0, 1), (0, 2)) == Ok(Fraction(2))
    assert pair_a.value.zero_rel(pair_c.value) == Ok(False)

    # All-zero tables form a single null class separate from nonzero tables.
    null_a = ConformalEdgeTable.from_edge_squares({(0, 1): 0, (0, 2): 0})
    null_b = ConformalEdgeTable.from_edge_squares({(0, 1): 0, (0, 2): 0})
    assert isinstance(null_a, Ok) and isinstance(null_b, Ok)
    assert null_a.value.zero_rel(null_b.value) == Ok(True)
    assert null_a.value.zero_rel(pair_a.value) == Ok(False)


def test_local_vertex_weyl_rescaling_preserves_cones_and_cross_ratios() -> None:
    tbl = _lorentzian_aniso_table()
    weyl_res = tbl.rescale_vertex_weyl({0: 2, 1: 3, 2: 5, 3: 7, 4: 11})
    assert isinstance(weyl_res, Ok)
    weyl = weyl_res.value
    assert weyl.causal_cones() == tbl.causal_cones()
    cr_before = tbl.cross_ratio((0, 1), (2, 3), (0, 3), (1, 2))
    cr_after = weyl.cross_ratio((0, 1), (2, 3), (0, 3), (1, 2))
    assert isinstance(cr_before, Ok) and isinstance(cr_after, Ok)
    assert cr_before.value == cr_after.value
    assert tbl.zero_rel(weyl) == Ok(False)


def test_regular_4simplex_dihedral_cos_sq_invariant_and_volume_scaling() -> None:
    reg_edges = {(i, j): Fraction(1) for i in range(5) for j in range(i + 1, 5)}
    reg_res = ConformalEdgeTable.from_edge_squares(reg_edges, ((0, 1, 2, 3, 4),))
    assert isinstance(reg_res, Ok)
    reg = reg_res.value
    scaled_res = reg.rescale(Fraction(7, 3))
    assert isinstance(scaled_res, Ok)
    scaled = scaled_res.value

    cm_det = cayley_menger_det((0, 1, 2, 3, 4), reg.to_dict())
    assert cm_det == Ok(Fraction(-5))
    h1 = hinge_dihedral_cos_sq_invariant((0, 1, 2, 3, 4), (0, 1, 2), reg.to_dict())
    h2 = hinge_dihedral_cos_sq_invariant((0, 1, 2, 3, 4), (0, 1, 2), scaled.to_dict())
    assert isinstance(h1, Ok) and isinstance(h2, Ok)
    assert h1.value["cos_sq_ratio"] == Fraction(1, 16)
    assert h2.value["cos_sq_ratio"] == Fraction(1, 16)

    v1 = simplex_squared_volume((0, 1, 2, 3, 4), reg.to_dict())
    v2 = simplex_squared_volume((0, 1, 2, 3, 4), scaled.to_dict())
    assert isinstance(v1, Ok) and isinstance(v2, Ok)
    assert v2.value == v1.value * (Fraction(7, 3) ** 4)

    # Lorentzian Kasner 4-simplex at u = 1/2.
    kasner_tbl_res = build_kasner_simplicial_table()
    assert isinstance(kasner_tbl_res, Ok)
    kasner_tbl = kasner_tbl_res.value
    k_v4 = simplex_squared_volume((0, 1, 2, 3, 4), kasner_tbl.to_dict())
    k_v3 = simplex_squared_volume((0, 1, 2, 3), kasner_tbl.to_dict())
    assert k_v4 == Ok(Fraction(-1, 36864))
    assert k_v3 == Ok(Fraction(1, 2304))

    kasner_scaled = kasner_tbl.rescale(5)
    assert isinstance(kasner_scaled, Ok)
    kh1 = hinge_dihedral_cos_sq_invariant((0, 1, 2, 3, 4), (1, 2, 3), kasner_tbl.to_dict())
    kh2 = hinge_dihedral_cos_sq_invariant((0, 1, 2, 3, 4), (1, 2, 3), kasner_scaled.value.to_dict())
    assert isinstance(kh1, Ok) and isinstance(kh2, Ok)
    assert kh1.value["cos_sq_ratio"] == kh2.value["cos_sq_ratio"]


def test_external_scale_terms_lift_recovers_exact_metric_table() -> None:
    tbl = _lorentzian_aniso_table()
    scaled_res = tbl.rescale(Fraction(3, 5))
    assert isinstance(scaled_res, Ok)
    ext_res = ExternalScaleTerms.create(
        anchor_edge=(0, 1),
        anchor_interval_sq=Fraction(-1),
        provider_id="ruler_clock_provider",
    )
    assert isinstance(ext_res, Ok)
    lifted_res = scaled_res.value.lift_with_scale_terms(ext_res.value)
    assert isinstance(lifted_res, Ok)
    lifted = lifted_res.value
    assert lifted.edge_squares == tbl.edge_squares
    assert "external_ruler_calibration" in lifted.terms.holds_on
    assert ("ruler_clock_provider", tbl.terms.node_id) in lifted.terms.supplies_terms


def test_gravitational_descent_dichotomy_without_external_scale_terms() -> None:
    tbl = _lorentzian_aniso_table()
    rep_res = classify_observable_descent(tbl)
    assert isinstance(rep_res, Ok)
    rep = rep_res.value
    assert rep.dichotomy_holds is True
    assert rep.supplied_scale_rank == 0
    assert rep.overall_rank_deficit == 3

    scale_free_expected = {
        ObservableKind.DIHEDRAL_BOOST_RATIO,
        ObservableKind.CAUSAL_CONE,
        ObservableKind.WEYL_ANISOTROPY_RATIO,
        ObservableKind.NULL_FOCUSING_SIGN,
        ObservableKind.PROJECTIVE_EDGE_RATIO,
    }
    assert set(rep.descending_observables) == scale_free_expected
    assert len(rep.obstructed_observables) == 8
    for entry in rep.entries:
        if entry.observable_kind in scale_free_expected:
            assert entry.descends is True
            assert entry.class_constant is True
            assert entry.obstruction is None
            assert entry.quotient_value is not None
        else:
            assert entry.descends is False
            assert entry.class_constant is False
            assert entry.obstruction is not None
            assert entry.obstruction.is_active() is True
            assert entry.obstruction.witness_scale_factor == Fraction(2)


def test_dimensional_rank_tower_l_t_rank2_vs_l_m_t_rank3() -> None:
    tbl = _lorentzian_aniso_table()
    lt_res = ExternalScaleTerms.create(
        length_scale=1,
        time_scale=1,
        anchor_edge=(0, 1),
        anchor_interval_sq=-1,
    )
    assert isinstance(lt_res, Ok)
    assert lt_res.value.dimension_rank() == 2

    rep_lt_res = classify_observable_descent(tbl, scale_terms=lt_res.value)
    assert isinstance(rep_lt_res, Ok)
    rep_lt = rep_lt_res.value
    assert rep_lt.supplied_scale_rank == 2
    assert rep_lt.overall_rank_deficit == 1
    assert rep_lt.minimal_missing_terms == ("mass_scale",)
    assert set(rep_lt.obstructed_observables) == {
        ObservableKind.MASS_SCALE_OBSERVABLE,
        ObservableKind.PLANCK_ACTION_HBAR,
        ObservableKind.NEWTON_GRAVITY_G,
    }
    for entry in rep_lt.entries:
        if entry.observable_kind in rep_lt.obstructed_observables:
            assert entry.obstruction is not None
            assert entry.obstruction.missing_terms == ("mass_scale",)
            assert entry.obstruction.rank_deficit == 1

    lmt_res = ExternalScaleTerms.create(
        length_scale=1,
        time_scale=1,
        mass_scale=1,
        anchor_edge=(0, 1),
        anchor_interval_sq=-1,
    )
    assert isinstance(lmt_res, Ok)
    assert lmt_res.value.dimension_rank() == 3
    rep_lmt_res = classify_observable_descent(tbl, scale_terms=lmt_res.value)
    assert isinstance(rep_lmt_res, Ok)
    rep_lmt = rep_lmt_res.value
    assert rep_lmt.supplied_scale_rank == 3
    assert rep_lmt.overall_rank_deficit == 0
    assert rep_lmt.obstructed_observables == ()
    assert len(rep_lmt.descending_observables) == 13


def test_kasner_anisotropic_pinch_continuation_and_metric_degeneration() -> None:
    u_vals = (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 16))
    rep_res = kasner_pinch_continuation(
        exponents=(Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
        u_values=u_vals,
    )
    reexport_res = kasner_pinch_reexport(
        exponents=(Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
        u_values=u_vals,
    )
    assert rep_res == reexport_res
    assert isinstance(rep_res, Ok)
    rep = rep_res.value

    assert rep.time_power_denominator == 3
    assert rep.causal_cones_continue_cleanly is True
    assert rep.equal_exponent_ratios_continue is True
    assert rep.null_focusing_sign_invariant is True
    assert rep.metric_continuation_fails_at_pinch is True
    assert rep.metric_rank_deficit == 2
    assert rep.lmt_rank_deficit == 3

    for u, step in zip(u_vals, rep.steps, strict=True):
        assert step.proper_time_t == u**3
        assert step.isotropic_plane_ratio == Fraction(1)
        assert step.anisotropic_cross_ratio == u**6
        assert step.spatial_volume_sq == (u**6) / 36
        assert step.four_volume_sq == -(u**6) / 576
        assert step.kretschmann_scalar == Fraction(64, 27) / (u**12)


def test_kasner_isotropic_conformal_pinch_preserves_full_quotient_class() -> None:
    u_vals = (Fraction(1, 2), Fraction(1, 4), Fraction(1, 8))
    rep_res = kasner_pinch_continuation(
        exponents=(Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
        u_values=u_vals,
        pinch_mode="isotropic_conformal_pinch",
    )
    assert isinstance(rep_res, Ok)
    rep = rep_res.value
    assert rep.conformal_class_invariant is True
    assert rep.causal_cones_continue_cleanly is True
    assert rep.metric_continuation_fails_at_pinch is True
    assert rep.steps[1].four_volume_sq == rep.steps[0].four_volume_sq * (Fraction(1, 2) ** 8)


def test_kasner_legacy_benchmarks_and_simplicial_builder_remain_intact() -> None:
    cv = curved_vacuum_test()
    assert cv["kretschmann"] == "64/27"
    jet = evaluate_kasner_vacuum_jet(t=Fraction(1, 8))
    assert isinstance(jet, Ok)
    assert jet.value["kretschmann"] == str(Fraction(64, 27) * (8**4))

    tbl_res = build_kasner_simplicial_table(u=Fraction(1, 2))
    assert isinstance(tbl_res, Ok)
    assert "kasner_vacuum_exponents" in tbl_res.value.terms.holds_on
    assert tbl_res.value.to_dict()[(0, 1)] == Fraction(1, 16)
    assert tbl_res.value.to_dict()[(0, 4)] == Fraction(-1)


@pytest.mark.parametrize(
    ("fn", "expected_code"),
    [
        (lambda: ConformalEdgeTable.from_edge_squares({(0, 1): 1.5}), "FLOAT_NOT_ALLOWED"),
        (lambda: ConformalEdgeTable.from_edge_squares({(0, 1): True}), "BOOL_NOT_ALLOWED"),
        (lambda: ConformalEdgeTable.from_edge_squares({}), "EMPTY_EDGE_TABLE"),
        (lambda: ConformalEdgeTable.from_edge_squares({(0, 0): 1}), "SELF_LOOP_EDGE"),
        (
            lambda: ConformalEdgeTable.from_edge_squares({(0, 1): 2, (1, 0): 3}),
            "CONFLICTING_EDGE_VALUE",
        ),
        (lambda: ExternalScaleTerms.create(length_scale=0), "NONPOSITIVE_SCALE_TERM"),
        (lambda: ExternalScaleTerms.create(length_scale=1.0), "FLOAT_NOT_ALLOWED"),
        (lambda: ExternalScaleTerms.create(anchor_edge=(0, 1)), "INCOMPLETE_ANCHOR_TERM"),
        (
            lambda: ExternalScaleTerms.create(anchor_edge=(0, 1), anchor_interval_sq=0),
            "ZERO_ANCHOR_INTERVAL",
        ),
        (lambda: Terms.create("n", ()), "EMPTY_TERMS"),
        (
            lambda: kasner_pinch_continuation(exponents=(Fraction(2, 3), Fraction(2, 3), 0)),
            "INVALID_KASNER_EXPONENTS",
        ),
        (lambda: kasner_pinch_continuation(u_values=(0,)), "NONPOSITIVE_TIME"),
        (lambda: kasner_pinch_continuation(pinch_mode="bad"), "INVALID_PINCH_MODE"),
        (lambda: build_kasner_simplicial_table(u=-1), "NONPOSITIVE_TIME"),
    ],
)
def test_negative_controls_constructors_and_parsers(fn: object, expected_code: str) -> None:
    assert callable(fn)
    res = fn()
    assert isinstance(res, Err)
    assert res.refusal is True
    assert res.error.code == expected_code


def test_negative_controls_table_operations_and_obstruction_guards() -> None:
    tbl = _lorentzian_aniso_table()
    zero_scale = tbl.rescale(0)
    assert isinstance(zero_scale, Err)
    assert zero_scale.refusal is True
    assert zero_scale.error.code == "NONPOSITIVE_RESCALING"
    bad_scale = tbl.rescale(-2)
    assert isinstance(bad_scale, Err) and bad_scale.error.code == "NONPOSITIVE_RESCALING"

    bad_weyl = tbl.rescale_vertex_weyl({0: 1})
    assert isinstance(bad_weyl, Err) and bad_weyl.error.code == "MISSING_WEYL_FACTOR"

    bad_ratio = tbl.projective_ratio((0, 1), (1, 4))
    assert isinstance(bad_ratio, Err) and bad_ratio.error.code == "ZERO_EDGE_DENOMINATOR"

    bad_cr = tbl.cross_ratio((0, 1), (2, 3), (0, 3), (1, 4))
    assert isinstance(bad_cr, Err) and bad_cr.error.code == "ZERO_EDGE_DENOMINATOR"

    other_res = ConformalEdgeTable.from_edge_squares({(0, 1): 1})
    assert isinstance(other_res, Ok)
    mismatch = tbl.zero_rel(other_res.value)
    assert isinstance(mismatch, Err) and mismatch.error.code == "EDGE_SET_MISMATCH"

    conflict_ext = ExternalScaleTerms.create(anchor_edge=(0, 1), anchor_interval_sq=1)
    assert isinstance(conflict_ext, Ok)
    lift_err = tbl.lift_with_scale_terms(conflict_ext.value)
    assert isinstance(lift_err, Err) and lift_err.error.code == "CAUSAL_SIGN_CONFLICT"

    bad_probe = classify_observable_descent(tbl, probe_scale_factor=1)
    assert isinstance(bad_probe, Err) and bad_probe.error.code == "INVALID_PROBE_SCALE"

    bad_obs = classify_observable_descent(tbl, observables=("not_an_observable",))
    assert isinstance(bad_obs, Err) and bad_obs.error.code == "UNKNOWN_OBSERVABLE"

    null_edges = {(i, j): Fraction(0) for i in range(5) for j in range(i + 1, 5)}
    deg_hinge = hinge_dihedral_cos_sq_invariant((0, 1, 2, 3, 4), (0, 1, 2), null_edges)
    assert isinstance(deg_hinge, Err) and deg_hinge.error.code == "DEGENERATE_FACET_FOR_HINGE"

    sig = DimensionalSignature(0, 0, 0, 0)
    assert sig.is_scale_free() is True
    ob = ActiveObstruction("k", True, True, False, Fraction(2), ("length_scale",), 1, "not guarded")
    assert ob.is_active() is False

    conflict_k = classify_observable_descent(
        tbl,
        kasner_exponents=(Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
        kretschmann_numerator=Fraction(1),
    )
    assert isinstance(conflict_k, Err) and conflict_k.error.code == "CONFLICTING_CURVATURE_DATUM"


def test_kretschmann_scalar_rejects_hardcoded_64_27_across_flat_and_bkl_tables() -> None:
    reg_edges = {(i, j): Fraction(1) for i in range(5) for j in range(i + 1, 5)}
    reg_res = ConformalEdgeTable.from_edge_squares(reg_edges, ((0, 1, 2, 3, 4),))
    assert isinstance(reg_res, Ok)
    lmt_reg = ExternalScaleTerms.create(
        length_scale=1,
        time_scale=1,
        mass_scale=1,
        anchor_edge=(0, 1),
        anchor_interval_sq=1,
    )
    assert isinstance(lmt_reg, Ok)
    reg_rep = classify_observable_descent(reg_res.value, scale_terms=lmt_reg.value)
    assert isinstance(reg_rep, Ok)
    reg_k = next(
        e for e in reg_rep.value.entries if e.observable_kind is ObservableKind.KRETSCHMANN_SCALAR
    )
    assert reg_k.quotient_value == Fraction(0)
    assert reg_k.quotient_value != Fraction(64, 27)

    flat_pinch = kasner_pinch_continuation(
        exponents=(Fraction(1), Fraction(0), Fraction(0)),
        u_values=(Fraction(1), Fraction(1, 2)),
    )
    assert isinstance(flat_pinch, Ok)
    for step in flat_pinch.value.steps:
        assert step.kretschmann_scalar == Fraction(0)
        k_entry = next(
            e
            for e in step.descent_report.entries
            if e.observable_kind is ObservableKind.KRETSCHMANN_SCALAR
        )
        assert k_entry.descends is True
        assert k_entry.obstruction is None
        assert k_entry.quotient_value == Fraction(0)
        assert k_entry.quotient_value != Fraction(64, 27)

    bkl_exp = (Fraction(6, 7), Fraction(3, 7), Fraction(-2, 7))
    bkl_pinch = kasner_pinch_continuation(
        exponents=bkl_exp,
        u_values=(Fraction(1), Fraction(1, 2)),
    )
    assert isinstance(bkl_pinch, Ok)
    unit_step, half_step = bkl_pinch.value.steps
    assert unit_step.kretschmann_scalar == Fraction(576, 343)
    assert half_step.kretschmann_scalar == Fraction(576, 343) * (128**4)

    anchor_unit = ExternalScaleTerms.create(
        anchor_edge=(0, 4),
        anchor_interval_sq=-1,
        time_scale=1,
    )
    assert isinstance(anchor_unit, Ok)
    bkl_rep_unit = classify_observable_descent(
        unit_step.table,
        scale_terms=anchor_unit.value,
        kasner_exponents=bkl_exp,
    )
    assert isinstance(bkl_rep_unit, Ok)
    bkl_k_unit = next(
        e
        for e in bkl_rep_unit.value.entries
        if e.observable_kind is ObservableKind.KRETSCHMANN_SCALAR
    )
    assert bkl_k_unit.quotient_value == Fraction(576, 343)

    anchor_half = ExternalScaleTerms.create(
        anchor_edge=(0, 4),
        anchor_interval_sq=-1,
        time_scale=Fraction(1, 128),
    )
    assert isinstance(anchor_half, Ok)
    bkl_rep_half = classify_observable_descent(
        half_step.table,
        scale_terms=anchor_half.value,
        kasner_exponents=bkl_exp,
    )
    assert isinstance(bkl_rep_half, Ok)
    bkl_k_half = next(
        e
        for e in bkl_rep_half.value.entries
        if e.observable_kind is ObservableKind.KRETSCHMANN_SCALAR
    )
    assert bkl_k_half.quotient_value == Fraction(576, 343) * (128**4)

    bkl_jet = evaluate_kasner_vacuum_jet(exponents=bkl_exp)
    assert isinstance(bkl_jet, Ok)
    assert bkl_jet.value["metric"] == "diag(-1,t^(12/7),t^(6/7),t^(-4/7))"


def test_unanchored_scale_terms_never_claim_class_constant_with_differing_values() -> None:
    t1 = _lorentzian_aniso_table()
    t2_res = t1.rescale(2)
    assert isinstance(t2_res, Ok)
    t2 = t2_res.value

    unanchored = ExternalScaleTerms.create(length_scale=5, time_scale=2, mass_scale=3)
    assert isinstance(unanchored, Ok)
    r1 = classify_observable_descent(t1, scale_terms=unanchored.value)
    r2 = classify_observable_descent(t2, scale_terms=unanchored.value)
    assert isinstance(r1, Ok) and isinstance(r2, Ok)

    table_metric_kinds = {
        ObservableKind.PROPER_LENGTH_SQ,
        ObservableKind.PROPER_AREA_SQ,
        ObservableKind.PROPER_VOLUME_SQ,
        ObservableKind.CLOCK_PROPER_TIME_SQ,
        ObservableKind.KRETSCHMANN_SCALAR,
    }
    for e1, e2 in zip(r1.value.entries, r2.value.entries, strict=True):
        if e1.class_constant:
            assert e1.quotient_value == e2.quotient_value
        if e1.observable_kind in table_metric_kinds:
            assert e1.descends is False
            assert e1.class_constant is False
            assert e1.obstruction is not None
            assert e1.obstruction.missing_terms == ("conformal_gauge_scale",)

    anchored = ExternalScaleTerms.create(
        length_scale=5,
        time_scale=2,
        mass_scale=3,
        anchor_edge=(0, 1),
        anchor_interval_sq=-1,
    )
    assert isinstance(anchored, Ok)
    ar1 = classify_observable_descent(t1, scale_terms=anchored.value)
    ar2 = classify_observable_descent(t2, scale_terms=anchored.value)
    assert isinstance(ar1, Ok) and isinstance(ar2, Ok)
    for e1, e2 in zip(ar1.value.entries, ar2.value.entries, strict=True):
        assert e1.descends is True
        assert e1.class_constant is True
        assert e1.quotient_value == e2.quotient_value


def test_external_scale_terms_monotonicity_under_adding_length_scale() -> None:
    tbl = _lorentzian_aniso_table()
    for c_one in (False, True):
        base_terms = ExternalScaleTerms.create(
            anchor_edge=(0, 1),
            anchor_interval_sq=-1,
            relativistic_c_one=c_one,
        )
        plus_len_terms = ExternalScaleTerms.create(
            length_scale=1,
            anchor_edge=(0, 1),
            anchor_interval_sq=-1,
            relativistic_c_one=c_one,
        )
        assert isinstance(base_terms, Ok) and isinstance(plus_len_terms, Ok)
        rep_base = classify_observable_descent(tbl, scale_terms=base_terms.value)
        rep_plus = classify_observable_descent(tbl, scale_terms=plus_len_terms.value)
        assert isinstance(rep_base, Ok) and isinstance(rep_plus, Ok)
        desc_base = set(rep_base.value.descending_observables)
        desc_plus = set(rep_plus.value.descending_observables)
        assert desc_base.issubset(desc_plus)
        assert ObservableKind.CLOCK_PROPER_TIME_SQ in desc_plus
        assert ObservableKind.KRETSCHMANN_SCALAR in desc_plus


def test_clock_proper_time_sq_under_relativistic_c_one_and_non_unit_anchor() -> None:
    t1 = _lorentzian_aniso_table()
    t2_res = t1.rescale(2)
    assert isinstance(t2_res, Ok)

    non_unit_terms = ExternalScaleTerms.create(
        anchor_edge=(0, 1),
        anchor_interval_sq=-9,
        relativistic_c_one=True,
    )
    assert isinstance(non_unit_terms, Ok)
    r1 = classify_observable_descent(t1, scale_terms=non_unit_terms.value)
    r2 = classify_observable_descent(t2_res.value, scale_terms=non_unit_terms.value)
    assert isinstance(r1, Ok) and isinstance(r2, Ok)
    c1 = next(
        e for e in r1.value.entries if e.observable_kind is ObservableKind.CLOCK_PROPER_TIME_SQ
    )
    c2 = next(
        e for e in r2.value.entries if e.observable_kind is ObservableKind.CLOCK_PROPER_TIME_SQ
    )
    assert c1.descends is True and c1.class_constant is True
    assert c1.quotient_value == Fraction(9)
    assert c2.quotient_value == Fraction(9)

    scaled_c1_terms = ExternalScaleTerms.create(
        anchor_edge=(0, 1),
        anchor_interval_sq=-1,
        length_scale=5,
        relativistic_c_one=True,
    )
    assert isinstance(scaled_c1_terms, Ok)
    r3 = classify_observable_descent(t1, scale_terms=scaled_c1_terms.value)
    assert isinstance(r3, Ok)
    c3 = next(
        e for e in r3.value.entries if e.observable_kind is ObservableKind.CLOCK_PROPER_TIME_SQ
    )
    assert c3.descends is True
    assert c3.quotient_value == Fraction(25)

    unanchored_c1 = ExternalScaleTerms.create(length_scale=5, relativistic_c_one=True)
    assert isinstance(unanchored_c1, Ok)
    r4 = classify_observable_descent(t1, scale_terms=unanchored_c1.value)
    assert isinstance(r4, Ok)
    c4 = next(
        e for e in r4.value.entries if e.observable_kind is ObservableKind.CLOCK_PROPER_TIME_SQ
    )
    assert c4.descends is False
    assert c4.obstruction is not None
    assert c4.obstruction.missing_terms == ("conformal_gauge_scale",)


def test_degenerate_zero_volume_and_all_zero_table_guarded_false() -> None:
    null_edges = {(i, j): Fraction(0) for i in range(5) for j in range(i + 1, 5)}
    null_res = ConformalEdgeTable.from_edge_squares(null_edges, ((0, 1, 2, 3, 4),))
    assert isinstance(null_res, Ok)
    null_rep = classify_observable_descent(null_res.value)
    assert isinstance(null_rep, Ok)
    for entry in null_rep.value.entries:
        if entry.dimensional_signature.edge_square_degree != 0:
            assert entry.obstruction is None
            assert entry.descends is True
            assert entry.class_constant is True
        if entry.observable_kind is ObservableKind.DIHEDRAL_BOOST_RATIO:
            assert isinstance(entry.quotient_value, tuple)
            assert all(val is None for _, val in entry.quotient_value)

    collinear_edges = {(i, j): Fraction((j - i) ** 2) for i in range(5) for j in range(i + 1, 5)}
    col_res = ConformalEdgeTable.from_edge_squares(collinear_edges, ((0, 1, 2, 3, 4),))
    assert isinstance(col_res, Ok)
    assert simplex_squared_volume((0, 1, 2, 3, 4), col_res.value.to_dict()) == Ok(Fraction(0))
    col_rep = classify_observable_descent(col_res.value)
    assert isinstance(col_rep, Ok)
    by_kind = {e.observable_kind: e for e in col_rep.value.entries}
    vol_entry = by_kind[ObservableKind.PROPER_VOLUME_SQ]
    assert vol_entry.obstruction is None
    assert vol_entry.descends is True
    assert vol_entry.quotient_value == Fraction(0)
    for kind in (ObservableKind.PROPER_LENGTH_SQ, ObservableKind.PROPER_AREA_SQ):
        assert by_kind[kind].obstruction is not None
        assert by_kind[kind].obstruction.guarded is True


def test_kasner_equal_exponent_symmetry_all_permutations_and_multi_simplex_descent() -> None:
    for exp in (
        (Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
        (Fraction(2, 3), Fraction(-1, 3), Fraction(2, 3)),
        (Fraction(-1, 3), Fraction(2, 3), Fraction(2, 3)),
    ):
        pinch_res = kasner_pinch_continuation(
            exponents=exp,
            u_values=(Fraction(1, 2), Fraction(1, 4)),
        )
        assert isinstance(pinch_res, Ok)
        assert pinch_res.value.equal_exponent_ratios_continue is True
        for step in pinch_res.value.steps:
            assert step.isotropic_plane_ratio == Fraction(1)

    base_edges = dict(_lorentzian_aniso_table().edge_squares)
    multi_edges = dict(base_edges)
    for j in range(1, 5):
        multi_edges[(j, 5)] = Fraction(2 if j != 4 else 6)
    multi_edges[(0, 5)] = Fraction(7)
    s0 = (0, 1, 2, 3, 4)
    s1 = (1, 2, 3, 4, 5)
    m_res = ConformalEdgeTable.from_edge_squares(multi_edges, (s0, s1))
    assert isinstance(m_res, Ok)
    m_scaled_res = m_res.value.rescale(Fraction(3, 5))
    assert isinstance(m_scaled_res, Ok)

    rep1 = classify_observable_descent(m_res.value)
    rep2 = classify_observable_descent(m_scaled_res.value)
    assert isinstance(rep1, Ok) and isinstance(rep2, Ok)

    by_k1 = {e.observable_kind: e for e in rep1.value.entries}
    by_k2 = {e.observable_kind: e for e in rep2.value.entries}
    for kind in (
        ObservableKind.DIHEDRAL_BOOST_RATIO,
        ObservableKind.WEYL_ANISOTROPY_RATIO,
        ObservableKind.NULL_FOCUSING_SIGN,
    ):
        val1 = by_k1[kind].quotient_value
        val2 = by_k2[kind].quotient_value
        assert isinstance(val1, tuple) and len(val1) == 2
        assert val1[0][0] == s0 and val1[1][0] == s1
        assert val1 == val2

    anchored = ExternalScaleTerms.create(
        length_scale=2,
        time_scale=2,
        mass_scale=3,
        anchor_edge=(0, 1),
        anchor_interval_sq=-1,
    )
    assert isinstance(anchored, Ok)
    vol_rep = classify_observable_descent(m_res.value, scale_terms=anchored.value)
    assert isinstance(vol_rep, Ok)
    vol_entry = next(
        e for e in vol_rep.value.entries if e.observable_kind is ObservableKind.PROPER_VOLUME_SQ
    )
    assert isinstance(vol_entry.quotient_value, tuple) and len(vol_entry.quotient_value) == 2

    perturbed_edges = dict(multi_edges)
    perturbed_edges[(1, 5)] = Fraction(11)
    p_res = ConformalEdgeTable.from_edge_squares(perturbed_edges, (s0, s1))
    assert isinstance(p_res, Ok)
    p_rep = classify_observable_descent(p_res.value)
    assert isinstance(p_rep, Ok)
    p_weyl = next(
        e for e in p_rep.value.entries if e.observable_kind is ObservableKind.WEYL_ANISOTROPY_RATIO
    ).quotient_value
    orig_weyl = by_k1[ObservableKind.WEYL_ANISOTROPY_RATIO].quotient_value
    assert isinstance(p_weyl, tuple) and isinstance(orig_weyl, tuple)
    assert p_weyl[0] == orig_weyl[0]
    assert p_weyl[1] != orig_weyl[1]


def test_c6_minkowski_unargued_descent_and_kasner_weyl_permutation_symmetry() -> None:
    aniso_rep = classify_observable_descent(_lorentzian_aniso_table())
    assert isinstance(aniso_rep, Ok)
    aniso_weyl = next(
        e
        for e in aniso_rep.value.entries
        if e.observable_kind is ObservableKind.WEYL_ANISOTROPY_RATIO
    )
    assert aniso_weyl.quotient_value == Fraction(6, 11)

    mink_tbl_res = build_kasner_simplicial_table(
        (Fraction(1), Fraction(0), Fraction(0)),
        u=Fraction(1),
    )
    assert isinstance(mink_tbl_res, Ok)
    mink_terms = ExternalScaleTerms.create(
        length_scale=1,
        time_scale=1,
        mass_scale=1,
        anchor_edge=(0, 4),
        anchor_interval_sq=-1,
    )
    assert isinstance(mink_terms, Ok)
    mink_rep = classify_observable_descent(mink_tbl_res.value, scale_terms=mink_terms.value)
    assert isinstance(mink_rep, Ok)
    mink_by_kind = {e.observable_kind: e for e in mink_rep.value.entries}
    assert mink_by_kind[ObservableKind.WEYL_ANISOTROPY_RATIO].quotient_value == Fraction(0)
    assert mink_by_kind[ObservableKind.KRETSCHMANN_SCALAR].quotient_value == Fraction(0)

    for exp in (
        (Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
        (Fraction(2, 3), Fraction(-1, 3), Fraction(2, 3)),
        (Fraction(-1, 3), Fraction(2, 3), Fraction(2, 3)),
    ):
        tbl_res = build_kasner_simplicial_table(exp, u=Fraction(1, 2))
        assert isinstance(tbl_res, Ok)
        rep_res = classify_observable_descent(tbl_res.value)
        assert isinstance(rep_res, Ok)
        weyl_entry = next(
            e
            for e in rep_res.value.entries
            if e.observable_kind is ObservableKind.WEYL_ANISOTROPY_RATIO
        )
        assert weyl_entry.quotient_value == Fraction(1323, 683)

