"""Unit, invariant, coupling, AST-purity, and refusal tests for Milestone M4 modules.

Covers:
1. ``gr_l1.domain.cochain.nonabelian_dfm`` (B_2(Q), diamond classification, P_5 DGA Bianchi,
   QM-207..211 residual import ledger).
2. ``gr_l1.domain.presheaf.horizon_report_fibre`` (DER-12800/12802 read-back invariance,
   Hadamard 1/2 obstruction, LGGR dichotomy, n^2 observer-refinement budget).
3. ``gr_l1.application.pipelines.presheaf_lp_coupling`` (checked S^3 and S^4 projections,
   presheaf mismatch, and a separate optional DFM LP).

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

from gr_l1.application.pipelines import (
    PresheafComplexLink,
    build_simplicial_overlap_presheaf,
    evaluate_presheaf_lp_coupling,
    evaluate_presheaf_mismatch,
    extract_simplicial_d0_and_overlap,
    run_3d_s3_presheaf_lp_coupling,
    run_4d_s4_presheaf_lp_coupling,
)
from gr_l1.domain.cochain import (
    DIAMOND_EDGES,
    B2Matrix,
    FiniteCarrierGraph,
    Mat2Q,
    build_residual_import_ledger,
    classify_diamond_connection,
    flat_cover_extension_p5,
    p5_dga_bianchi_residual,
    poset_p5_chains,
    spanning_tree_gauge_fix,
    two_stage_borel_dress,
)
from gr_l1.domain.geometry.complex import (
    SimplicialComplex,
    build_4simplex_boundary_3sphere,
    build_5simplex_boundary_4sphere,
)
from gr_l1.domain.presheaf import (
    CausalEvent,
    CausalSet,
    DensityMatrix,
    QuantumPresheaf,
    check_observer_refinement_budget,
    check_reversible_readback_invariance,
    exact_pair_factor_or_lggr_witness,
    find_lggr_witness,
    hadamard_integer_inverse_obstruction,
)
from gr_l1.domain.result import Err, Ok


def _b2(d1: int | Fraction, b: int | Fraction, d2: int | Fraction) -> B2Matrix:
    res = B2Matrix.try_new(d1, b, d2)
    assert isinstance(res, Ok)
    return res.value


def _m2(
    a00: int | Fraction, a01: int | Fraction, a10: int | Fraction, a11: int | Fraction
) -> Mat2Q:
    res = Mat2Q.try_new(a00, a01, a10, a11)
    assert isinstance(res, Ok)
    return res.value


def _gauge_b2_edges(
    edges: tuple[tuple[int, int], ...],
    base_mats: list[B2Matrix],
    potentials: list[B2Matrix],
) -> list[B2Matrix]:
    return [
        potentials[t].mul(mat).mul(potentials[s].inv())
        for (s, t), mat in zip(edges, base_mats, strict=True)
    ]


def test_m4_modules_ast_purity_and_zero_floats() -> None:
    """Invariant: M4 domain and coupling modules have zero floats and zero outer/spec imports."""
    exp_root = Path(__file__).resolve().parents[3]
    targets = (
        exp_root / "code" / "python" / "domain" / "cochain" / "nonabelian_dfm.py",
        exp_root / "code" / "python" / "domain" / "presheaf" / "horizon_report_fibre.py",
        exp_root / "code" / "python" / "application" / "pipelines" / "presheaf_lp_coupling.py",
    )
    forbidden = {"numpy", "scipy", "matplotlib", "cmath", "speculative", "subprocess"}
    for path in targets:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant):
                assert not isinstance(node.value, (float, complex)), (
                    f"Float/complex literal {node.value!r} in {path.name}"
                )
            elif isinstance(node, ast.Import):
                for alias in node.names:
                    root = alias.name.split(".")[0]
                    assert root not in forbidden, f"Forbidden import {root} in {path.name}"
            elif isinstance(node, ast.ImportFrom) and node.module is not None:
                parts = node.module.split(".")
                assert parts[0] not in forbidden, f"Forbidden import {node.module} in {path.name}"
                if len(parts) >= 2 and parts[0] == "gr_l1":
                    assert parts[1] not in {"infrastructure", "entrypoints"}


def test_exact_type_vo_equality_guards_on_m4_dataclasses() -> None:
    """Invariant: subclasses of frozen M4 domain/app dataclasses never compare equal."""

    class SubMat2Q(Mat2Q):
        pass

    class SubLink(PresheafComplexLink):
        pass

    base_mat = Mat2Q.identity()
    sub_mat = SubMat2Q(base_mat.entries)
    assert base_mat != sub_mat

    base_link = PresheafComplexLink(3, 5, 10, 5, (0, 1, 2), (0, 1, 2, 3), (0, 1, 2, 4))
    sub_link = SubLink(3, 5, 10, 5, (0, 1, 2), (0, 1, 2, 3), (0, 1, 2, 4))
    assert base_link != sub_link


def test_nonabelian_dfm_diamond_classification_and_two_stage_borel() -> None:
    """Verify GaugeTrivial vs FlatNontrivial vs Curved and two-stage B_2(Q) factorization."""
    potentials = [
        _b2(1, 0, 1),
        _b2(2, 3, Fraction(1, 2)),
        _b2(Fraction(1, 3), -2, 3),
        _b2(Fraction(3, 2), 5, Fraction(2, 3)),
    ]
    ident = B2Matrix.identity()

    trivial_edges = _gauge_b2_edges(DIAMOND_EDGES, [ident] * 5, potentials)
    trivial_rep = classify_diamond_connection(trivial_edges)
    assert isinstance(trivial_rep, Ok)
    assert trivial_rep.value.classification == "GaugeTrivial"
    assert trivial_rep.value.is_local_green and not trivial_rep.value.is_global_red

    flat_nontriv_edges = _gauge_b2_edges(
        DIAMOND_EDGES, [ident, ident, ident, ident, _b2(2, 3, Fraction(1, 2))], potentials
    )
    flat_rep = classify_diamond_connection(flat_nontriv_edges)
    assert isinstance(flat_rep, Ok)
    assert flat_rep.value.classification == "FlatNontrivial"
    assert flat_rep.value.is_local_green and flat_rep.value.is_global_red

    curved_edges = [_b2(2, 1, 1), _b2(1, 2, 3), ident, ident, ident]
    curved_rep = classify_diamond_connection(curved_edges)
    assert isinstance(curved_rep, Ok)
    assert curved_rep.value.classification == "Curved"
    assert not curved_rep.value.is_local_green and not curved_rep.value.is_global_red

    borel_conn = [
        _b2(2, 3, Fraction(1, 2)),
        _b2(3, -1, 2),
        _b2(Fraction(1, 2), 4, 3),
        _b2(4, 2, Fraction(1, 3)),
        _b2(Fraction(5, 2), -3, Fraction(2, 5)),
    ]
    dress_rep = two_stage_borel_dress(borel_conn, tree_edges=(0, 2, 3), alt_tree_edges=(0, 1, 4))
    assert isinstance(dress_rep, Ok)
    val = dress_rep.value
    assert val.stage1_all_unipotent
    assert val.stage1_tree_diagonal
    assert val.stage1_preserves_quotient
    assert val.stage2_all_diagonal
    assert val.factorization_matches_full_dressing
    assert val.stage2_matches_full_residual
    assert val.intertwiner_exact is True
    assert val.cycle_traces_dets_invariant is True


def test_p5_dga_bianchi_and_residual_import_ledger() -> None:
    """Verify P_5 flat cover extension, Bianchi D_A K = 0 under gauge, and QM-207..211 ledger."""
    flat_ok = flat_cover_extension_p5(
        {
            (0, 1): _m2(2, 1, 0, 1),
            (1, 3): _m2(1, 3, 0, 2),
            (0, 2): _m2(1, 2, 0, 2),
            (2, 3): _m2(2, 6, 0, 1),
            (3, 4): _m2(1, -1, 0, 1),
        }
    )
    assert isinstance(flat_ok, Ok)
    flat_bianchi = p5_dga_bianchi_residual(flat_ok.value)
    assert isinstance(flat_bianchi, Ok)
    assert flat_bianchi.value.curvature_is_zero
    assert flat_bianchi.value.bianchi_is_zero

    path_dep = flat_cover_extension_p5(
        {
            (0, 1): _m2(2, 1, 0, 1),
            (1, 3): _m2(1, 3, 0, 2),
            (0, 2): _m2(1, 1, 0, 1),
            (2, 3): _m2(2, 1, 0, 2),
            (3, 4): _m2(1, -1, 0, 1),
        }
    )
    assert isinstance(path_dep, Err) and path_dep.is_refusal()
    assert path_dep.error.code == "PATH_DEPENDENT_COVER"

    chains1 = poset_p5_chains(1)
    assert len(chains1) == 9
    assert len(poset_p5_chains(2)) == 7
    assert len(poset_p5_chains(3)) == 2

    a_cochain = {
        ch: _m2(1 + ((idx + 1) % 2), idx + 1, 0, 1 + ((idx + 2) % 2))
        for idx, ch in enumerate(chains1)
    }
    gauge_u = [
        _b2(2, 2, 3),
        _b2(1, Fraction(-3, 2), 2),
        _b2(Fraction(3, 4), Fraction(5, 3), 1),
        _b2(2, Fraction(-7, 4), Fraction(1, 3)),
        _b2(Fraction(4, 3), Fraction(11, 5), Fraction(3, 2)),
    ]
    bianchi_rep = p5_dga_bianchi_residual(a_cochain, vertex_gauge=gauge_u)
    assert isinstance(bianchi_rep, Ok)
    assert bianchi_rep.value.b_squared_is_zero
    assert not bianchi_rep.value.curvature_is_zero
    assert bianchi_rep.value.bianchi_is_zero
    assert bianchi_rep.value.gauged_covariance_exact is True
    assert bianchi_rep.value.gauged_bianchi_is_zero is True

    ledger = build_residual_import_ledger()
    assert tuple(entry.import_id for entry in ledger) == (
        "QM-207",
        "QM-208",
        "QM-209",
        "QM-210",
        "QM-211",
    )
    assert all(entry.authority_effect == "None" for entry in ledger)
    clock = next(entry for entry in ledger if entry.import_id == "QM-211")
    assert "proper subgroup of Q/Z" in clock.completion_step
    assert "(1/(d*2^k))" in clock.completion_step
    assert "completes to R/Z" in clock.completion_step


def test_nonabelian_dfm_refusals() -> None:
    """Negative controls: reject float, bool, singular, non-Borel, and disconnected inputs."""
    assert Mat2Q.try_new(0.5, 0, 0, 1).error.code == "FLOAT_FORBIDDEN"  # type: ignore[union-attr]
    assert Mat2Q.try_new(True, 0, 0, 1).error.code == "INVALID_SCALAR"  # type: ignore[union-attr]
    assert _m2(1, 2, 2, 4).try_inv().error.code == "SINGULAR_MATRIX"  # type: ignore[union-attr]
    assert B2Matrix.try_new(0, 1, 1).error.code == "SINGULAR_BOREL"  # type: ignore[union-attr]
    assert B2Matrix.try_from_mat2(_m2(1, 0, 1, 1)).error.code == "NOT_UPPER_TRIANGULAR"  # type: ignore[union-attr]
    assert FiniteCarrierGraph.try_create(3, ((0, 1),)).error.code == "DISCONNECTED_GRAPH"  # type: ignore[union-attr]
    assert FiniteCarrierGraph.try_create(2, ((0, 0),)).error.code == "SELF_LOOP"  # type: ignore[union-attr]
    assert FiniteCarrierGraph.try_create(2, ((0, 1), (1, 0))).error.code == "PARALLEL_EDGE"  # type: ignore[union-attr]
    bad_tree = spanning_tree_gauge_fix(4, DIAMOND_EDGES, [_b2(1, 0, 1)] * 5, tree_edges=(0, 1, 2))
    assert isinstance(bad_tree, Err) and bad_tree.error.code == "INVALID_SPANNING_TREE"


def test_horizon_report_fibre_hadamard_lggr_and_refinement() -> None:
    """Verify DER-12800/12802 invariance, Hadamard 1/2 obstruction, LGGR, and n^2 budget."""
    # Reversible step on injective vs horizon reports
    cyc = (1, 2, 3, 0)
    cyc_inv = (3, 0, 1, 2)
    inj_rep = check_reversible_readback_invariance(
        cyc, cyc_inv, (10, 20, 30, 40), {10: 0, 20: 1, 30: 2, 40: 3}
    )
    assert isinstance(inj_rep, Ok)
    assert inj_rep.value.readback_after_step_iff
    assert inj_rep.value.supplied_readback_valid is True
    assert inj_rep.value.stepped_readback_valid is True
    assert inj_rep.value.fibre_sizes_preserved
    assert inj_rep.value.collision_pairs_before == 0

    horizon_rep = check_reversible_readback_invariance(cyc, cyc_inv, (0, 0, 1, 1))
    assert isinstance(horizon_rep, Ok)
    assert not horizon_rep.value.report_has_readback
    assert not horizon_rep.value.stepped_has_readback
    assert horizon_rep.value.readback_after_step_iff
    assert horizon_rep.value.fibre_sizes_preserved
    assert horizon_rep.value.collision_pairs_before == 2
    assert horizon_rep.value.max_multiplicity_after == 2

    had_obs = hadamard_integer_inverse_obstruction()
    assert isinstance(had_obs, Ok)
    assert had_obs.value.determinant == -2
    assert had_obs.value.k_squared_is_twice_identity
    assert had_obs.value.is_injective
    assert not had_obs.value.has_integer_inverse
    assert had_obs.value.requires_half_extension
    assert had_obs.value.no_integer_preimage_witness == (1, 0)
    assert had_obs.value.rational_inverse == (
        (Fraction(1, 2), Fraction(1, 2)),
        (Fraction(1, 2), Fraction(-1, 2)),
    )

    perm_ok = hadamard_integer_inverse_obstruction(((0, 1), (1, 0)))
    assert isinstance(perm_ok, Ok) and perm_ok.value.has_integer_inverse

    # LGGR witness vs quotient factoring
    lggr_wit = find_lggr_witness(
        (0, 1, 2), lambda x, y: (x % 2) == (y % 2), lambda x: x % 2, lambda x: x
    )
    assert isinstance(lggr_wit, Ok) and lggr_wit.value is not None
    assert (lggr_wit.value.left, lggr_wit.value.right) == (0, 2)

    factor_ok = exact_pair_factor_or_lggr_witness(
        (0, 1, 2), lambda x, y: (x % 2) == (y % 2), lambda x: x % 2, lambda x: (x % 2) * 3
    )
    assert isinstance(factor_ok, Ok) and factor_ok.value.pair_factors_through_quotient

    # Observer refinement chain on 4 states (3 stages)
    ref_rep = check_observer_refinement_budget(
        4,
        stages=((0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 2, 3)),
        prefix_limit=6,
    )
    assert isinstance(ref_rep, Ok)
    assert ref_rep.value.steps == 2
    assert ref_rep.value.related_pair_counts == (16, 8, 4)
    assert ref_rep.value.reverse_factor_exists_all
    assert ref_rep.value.forward_factor_blocked_all
    assert ref_rep.value.budget_satisfied
    assert ref_rep.value.ghost_unrealized_checked
    assert not ref_rep.value.scope_fence.frozen_directed_colimit_claimed
    assert not ref_rep.value.scope_fence.topology_or_physics_claimed


def test_horizon_report_fibre_refusals() -> None:
    """Negative controls for horizon_report_fibre."""
    non_rev = check_reversible_readback_invariance((0, 0), (0, 1), (0, 1))
    assert isinstance(non_rev, Err) and non_rev.error.code == "NON_REVERSIBLE_STEP"

    bad_float = check_reversible_readback_invariance((0, 1), (0, 1), (0.5, 1))  # type: ignore[arg-type]
    assert isinstance(bad_float, Err) and bad_float.error.code == "FLOAT_FORBIDDEN"

    bad_diag = find_lggr_witness((0, 1), lambda _x, _y: True, lambda x: x, lambda x: x)
    assert isinstance(bad_diag, Err) and bad_diag.error.code == "DIAGNOSTIC_NOT_CONGRUENT"

    bad_rel = find_lggr_witness((0, 1), lambda x, y: x <= y, lambda _x: 0, lambda x: x)
    assert isinstance(bad_rel, Err) and bad_rel.error.code == "INVALID_ZERO_RELATION"

    not_ref = check_observer_refinement_budget(3, stages=((0, 1, 1), (0, 0, 1)))
    assert isinstance(not_ref, Err) and not_ref.error.code == "NOT_A_REFINEMENT"

    not_strict = check_observer_refinement_budget(3, stages=((0, 1, 1), (0, 1, 1)))
    assert isinstance(not_strict, Err) and not_strict.error.code == "NOT_STRICT_REFINEMENT"


def test_presheaf_projection_3d_s3_and_4d_s4_compatible_and_overlap_red() -> None:
    """Measure compatible and incompatible patches in the two verified projections."""
    for runner, exp_dim in (
        (run_3d_s3_presheaf_lp_coupling, 3),
        (run_4d_s4_presheaf_lp_coupling, 4),
    ):
        comp = runner(compatible=True)
        assert isinstance(comp, Ok)
        cv = comp.value
        assert cv.complex_link.simplex_dim == exp_dim
        assert cv.mismatch.cech_report.zero_coboundary_norm == 0
        assert cv.mismatch.overlap_receipt.is_compatible is True
        assert cv.mismatch.overlap_mismatch_sum == 0
        assert cv.mismatch.compatibility_regime == "Compatible"
        assert cv.mismatch.diagonal_marginal_gap_l1 == 0

        incomp = runner(compatible=False)
        assert isinstance(incomp, Ok)
        iv = incomp.value
        assert iv.complex_link.simplex_dim == exp_dim
        assert iv.mismatch.cech_report.zero_coboundary_norm == 0
        assert iv.mismatch.overlap_receipt.is_compatible is False
        assert iv.mismatch.overlap_mismatch_sum == Fraction(2, 1)
        assert iv.mismatch.diagonal_marginal_gap_l1 == Fraction(1, 1)
        assert iv.mismatch.compatibility_regime == "HasseGreenOverlapRed"


def test_presheaf_lp_coupling_with_b2_dfm_edges() -> None:
    """Couple B_2(Q) spanning-tree DFM on S^3 1-skeleton with exact_lp certification."""
    s3 = build_4simplex_boundary_3sphere()
    num_edges = len(s3.cells[1])
    potentials = [
        _b2(1, 0, 1),
        _b2(2, 1, 1),
        _b2(1, -3, 2),
        _b2(Fraction(1, 2), 4, 3),
        _b2(3, 2, Fraction(1, 2)),
    ]
    trivial_b2 = _gauge_b2_edges(tuple(s3.cells[1]), [B2Matrix.identity()] * num_edges, potentials)
    triv_rep = run_3d_s3_presheaf_lp_coupling(compatible=True, edge_b2_mats=trivial_b2)
    assert isinstance(triv_rep, Ok)
    assert triv_rep.value.dfm_classification == "GaugeTrivial"
    assert triv_rep.value.dfm_lp_result is not None
    assert triv_rep.value.dfm_lp_result.primal_obj == 0
    assert triv_rep.value.dfm_lp_result.duality_gap == 0

    curved_b2 = [_b2(2, 3, 1)] + [B2Matrix.identity()] * (num_edges - 1)
    curv_rep = run_3d_s3_presheaf_lp_coupling(compatible=False, edge_b2_mats=curved_b2)
    assert isinstance(curv_rep, Ok)
    assert curv_rep.value.dfm_classification == "Curved"
    assert curv_rep.value.dfm_lp_result is not None
    assert curv_rep.value.dfm_lp_result.primal_obj > 0
    assert curv_rep.value.dfm_lp_result.duality_gap == 0
    assert curv_rep.value.dfm_lp_result.is_certified is True


def test_presheaf_lp_coupling_refusals() -> None:
    """Negative controls: bad min_dim, float/bool tol, missing states, mismatched B2 length."""
    s3 = build_4simplex_boundary_3sphere()
    assert extract_simplicial_d0_and_overlap(s3, min_dim=2).error.code == "INVALID_DIMENSION"  # type: ignore[union-attr]

    built = build_simplicial_overlap_presheaf(s3, compatible=False, min_dim=3)
    assert isinstance(built, Ok)
    qp, link = built.value

    flt_err = evaluate_presheaf_lp_coupling(s3, qp, tolerance=0.5)  # type: ignore[arg-type]
    assert isinstance(flt_err, Err) and flt_err.error.code == "FLOAT_FORBIDDEN"

    bool_err = evaluate_presheaf_lp_coupling(s3, qp, tolerance=True)  # type: ignore[arg-type]
    assert isinstance(bool_err, Err) and bool_err.error.code == "INVALID_SCALAR"

    unindexed = QuantumPresheaf(
        causal_set=qp.causal_set, states=qp.states, event_indexed_qubits=False
    )
    idx_err = evaluate_presheaf_lp_coupling(s3, unindexed)
    assert isinstance(idx_err, Err) and idx_err.error.code == "EVENT_INDEXING_REQUIRED"

    e0, e1 = CausalEvent(0), CausalEvent(1)
    cs = CausalSet.from_relations((e0, e1), ((0, 1),))
    incomplete = QuantumPresheaf(causal_set=cs, event_indexed_qubits=True).try_assign_state(
        e0, DensityMatrix.maximally_mixed(2)
    )
    assert isinstance(incomplete, Ok)
    inc_err = evaluate_presheaf_lp_coupling(s3, incomplete.value)
    assert isinstance(inc_err, Err) and inc_err.error.code == "INCOMPLETE_STATE_ASSIGNMENT"

    bad_b2 = evaluate_presheaf_lp_coupling(
        s3, qp, comparison_map=link.comparison_map, edge_b2_mats=[B2Matrix.identity()]
    )
    assert isinstance(bad_b2, Err) and bad_b2.error.code == "SHAPE_MISMATCH"


def _patch_presheaf(
    root: DensityMatrix, patch_states: tuple[tuple[int, DensityMatrix], ...]
) -> QuantumPresheaf:
    assignments = ((0, root), (1, root), *patch_states)
    cs = CausalSet.from_relations(
        [CausalEvent(label) for label, _ in assignments],
        [(r, label) for r in (0, 1) for label, _ in patch_states],
    )
    qp = QuantumPresheaf(causal_set=cs, event_indexed_qubits=True)
    for label, state in assignments:
        assigned = qp.try_assign_state(CausalEvent(label), state)
        assert isinstance(assigned, Ok)
        qp = assigned.value
    return qp


def test_mismatch_is_invariant_under_patch_relabeling_and_uses_actual_hasse_defects() -> None:
    root = DensityMatrix.from_raw(2, [1, 0, 0, 0])
    diagonal = [0] * 64
    diagonal[0] = 1
    a = DensityMatrix.from_raw(8, diagonal)
    diagonal = [0] * 64
    diagonal[54] = 1  # |110><110| with sorted labels (0, 1, patch).
    b = DensityMatrix.from_raw(8, diagonal)

    for patches in (((5, a), (6, b)), ((6, a), (5, b))):
        outcome = evaluate_presheaf_mismatch(_patch_presheaf(root, patches))
        assert isinstance(outcome, Ok)
        report = outcome.value
        assert report.cech_report.zero_coboundary_norm == 4
        assert report.overlap_mismatch_sum == report.overlap_mismatch_max == 2
        assert report.compatibility_regime == "HasseRed"


def test_six_event_hasse_green_mismatch_is_invariant_under_patch_relabeling() -> None:
    s3 = build_4simplex_boundary_3sphere()
    built = build_simplicial_overlap_presheaf(s3)
    assert isinstance(built, Ok)
    base, _ = built.value
    a = base.get_state(CausalEvent(5))
    b = base.get_state(CausalEvent(6))
    assert isinstance(a, DensityMatrix) and isinstance(b, DensityMatrix)
    root = DensityMatrix.maximally_mixed(2)
    for labels in ((2, 3, 4, 5), (5, 2, 4, 3)):
        patches = tuple(zip(labels, (a, b, a, b), strict=True))
        outcome = evaluate_presheaf_mismatch(_patch_presheaf(root, patches))
        assert isinstance(outcome, Ok)
        report = outcome.value
        assert report.cech_report.zero_coboundary_norm == 0
        assert report.overlap_mismatch_sum == 8 and report.overlap_mismatch_max == 2
        assert report.compatibility_regime == "HasseGreenOverlapRed"


def test_comparison_map_is_required_and_bound_to_the_complex_and_causal_diamond() -> None:
    s3 = build_4simplex_boundary_3sphere()
    built = build_simplicial_overlap_presheaf(s3)
    assert isinstance(built, Ok)
    qp, link = built.value
    mapping = link.comparison_map
    assert mapping is not None
    absent = evaluate_presheaf_lp_coupling(s3, qp)
    assert isinstance(absent, Err) and absent.error.code == "PRESHEAF_MAP_REQUIRED"

    unrelated = _relabel_complex(build_5simplex_boundary_4sphere(), 100)
    wrong_complex = evaluate_presheaf_lp_coupling(
        unrelated, qp, min_dim=4, comparison_map=mapping
    )
    assert isinstance(wrong_complex, Err) and wrong_complex.error.code == "INVALID_SIMPLEX_PAIR"

    wrong_past = replace(mapping, vertex_events=((0, 0), (1, 5)), patch_events=(1, 6))
    mismatch = evaluate_presheaf_lp_coupling(s3, qp, comparison_map=wrong_past)
    assert isinstance(mismatch, Err) and mismatch.error.code == "PRESHEAF_MAP_MISMATCH"

    good = evaluate_presheaf_lp_coupling(s3, qp, comparison_map=mapping)
    assert isinstance(good, Ok) and good.value.complex_link.comparison_map == mapping
    assert good.value.complex_link.shared_overlap_vertices == (0, 1, 2)
    assert mapping.vertex_events == ((0, 0), (1, 1))


def _relabel_complex(complex_obj: SimplicialComplex, offset: int) -> SimplicialComplex:
    return SimplicialComplex(
        max_dim=complex_obj.max_dim,
        cells={
            dim: [tuple(vertex + offset for vertex in cell) for cell in cells]
            for dim, cells in complex_obj.cells.items()
        },
    )


def test_dfm_uses_compact_indices_for_noncontiguous_vertex_labels() -> None:
    s3 = build_4simplex_boundary_3sphere()
    ordinary = run_3d_s3_presheaf_lp_coupling(
        edge_b2_mats=[B2Matrix.identity()] * s3.num_edges
    )
    assert isinstance(ordinary, Ok)
    shifted = _relabel_complex(s3, 10)
    built = build_simplicial_overlap_presheaf(shifted)
    assert isinstance(built, Ok)
    qp, link = built.value
    translated = evaluate_presheaf_lp_coupling(
        shifted, qp, comparison_map=link.comparison_map,
        edge_b2_mats=[B2Matrix.identity()] * shifted.num_edges,
    )
    assert isinstance(translated, Ok)
    assert translated.value.dfm_classification == ordinary.value.dfm_classification
    assert translated.value.dfm_classification == "GaugeTrivial"
    assert translated.value.dfm_lp_result == ordinary.value.dfm_lp_result
    assert translated.value.complex_link.shared_overlap_vertices == (10, 11, 12)
