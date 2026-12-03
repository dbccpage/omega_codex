"""Unit and property tests for Milestone 2 (Features F4, F5, F6).

Tests container-free CausalDiamondPatch / OverlapTerms / PatchNetwork, exact
rational Bland-rule Simplex marginal-gluing LP, Hermitian global consistency
quotient LP, QuantumPresheaf / CechCohomology bridge, Schur capacity bounds,
and C12 / C12b descent-deficit witnesses.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from gr_l1.domain.presheaf.basic_matrix import BasicMatrix, GaussianRational
from gr_l1.domain.presheaf.causal_set import CausalEvent, CausalSet
from gr_l1.domain.presheaf.density import DensityMatrix, DensityMatrixCandidate
from gr_l1.domain.presheaf.horizon_gluing import (
    C12DescentDeficitWitness,
    CausalDiamondPatch,
    GlueResidualReceipt,
    HorizonCapacityReceipt,
    OverlapTerms,
    PatchNetwork,
    _solve_simplex_marginal_l1,
    c12_descent_deficit_witness,
    check_observable_descent,
    compute_glue_lp_residual,
    compute_overlap_terms,
    horizon_capacity_deficit,
)
from gr_l1.domain.presheaf.quantum_presheaf import (
    CechCohomology,
    QuantumPresheaf,
    try_observer_pairing,
)
from gr_l1.domain.result import Err, Ok


def _gi(re: int | Fraction, im: int | Fraction = 0) -> GaussianRational:
    return GaussianRational.new(re, im)


def _pauli_z() -> BasicMatrix[GaussianRational]:
    res = BasicMatrix.from_rows(
        [[_gi(1), _gi(0)], [_gi(0), _gi(-1)]]
    )
    assert isinstance(res, Ok)
    return res.value


def _pauli_x() -> BasicMatrix[GaussianRational]:
    res = BasicMatrix.from_rows(
        [[_gi(0), _gi(1)], [_gi(1), _gi(0)]]
    )
    assert isinstance(res, Ok)
    return res.value


def _ket_plus_density() -> DensityMatrix:
    half = Fraction(1, 2)
    return DensityMatrix.from_raw(2, [half, half, half, half])


def _ket_minus_density() -> DensityMatrix:
    half = Fraction(1, 2)
    neg_half = Fraction(-1, 2)
    return DensityMatrix.from_raw(2, [half, neg_half, neg_half, half])


def test_causal_diamond_patch_validation_and_refusals() -> None:
    rho = DensityMatrix.maximally_mixed(4)
    p_res = CausalDiamondPatch.try_create(
        "D0",
        (0, 1),
        rho,
        boundary_terms={"area": Fraction(3, 2)},
        holds_on=("term_a",),
    )
    assert isinstance(p_res, Ok)
    patch = p_res.value
    assert patch.patch_id == "D0"
    assert patch.boundary_terms == (("area", Fraction(3, 2)),)
    assert patch.holds_on == ("term_a",)
    assert patch.authority_effect == "None"

    class SubPatch(CausalDiamondPatch):
        pass

    sub = SubPatch(
        patch_id=patch.patch_id,
        event_labels=patch.event_labels,
        local_state=patch.local_state,
        boundary_terms=patch.boundary_terms,
        holds_on=patch.holds_on,
    )
    assert patch != sub
    patch_copy_res = CausalDiamondPatch.try_create(
        "D0",
        (0, 1),
        rho,
        boundary_terms={"area": Fraction(3, 2)},
        holds_on=("term_a",),
    )
    assert isinstance(patch_copy_res, Ok)
    patch_copy = patch_copy_res.value
    assert patch == patch_copy and hash(patch) == hash(patch_copy)

    bad_cand_mat = BasicMatrix.from_rows([[_gi(1), _gi(0)], [_gi(0), _gi(0)]])
    assert isinstance(bad_cand_mat, Ok)
    bad_unnorm = DensityMatrixCandidate(bad_cand_mat.value)
    assert CausalDiamondPatch.try_create("", (0, 1), rho).is_refusal()
    assert CausalDiamondPatch.try_create(
        "D", (True,), DensityMatrix.maximally_mixed(2)
    ).is_refusal()
    assert CausalDiamondPatch.try_create("D", (0, 0), rho).is_refusal()
    assert CausalDiamondPatch.try_create("D", (0,), rho).is_refusal()
    assert CausalDiamondPatch.try_create(
        "D", (0, 1), rho, boundary_terms={"x": 0.5}
    ).is_refusal()
    assert CausalDiamondPatch.try_create(
        "D", (0, 1), rho, boundary_terms={"x": 1 + 0j}
    ).is_refusal()
    assert CausalDiamondPatch.try_create(
        "D", (0, 1), rho, boundary_terms={"x": True}
    ).is_refusal()
    assert CausalDiamondPatch.try_create("D", (0,), bad_unnorm).is_ok()
    bad_non_psd = DensityMatrixCandidate.from_raw(2, [2, 0, 0, -1])
    assert CausalDiamondPatch.try_create("D", (0,), bad_non_psd).is_refusal()


def test_overlap_terms_pairings_boundary_mismatches_and_nerve_bridge() -> None:
    half = Fraction(1, 2)
    bell_diag = DensityMatrix.from_diagonal_probs([half, Fraction(0), Fraction(0), half])
    p0_res = CausalDiamondPatch.try_create(
        "P0", (0, 1), bell_diag, boundary_terms={"flux": Fraction(1, 2)}, holds_on=("h1",)
    )
    p1_res = CausalDiamondPatch.try_create(
        "P1", (1, 2), bell_diag, boundary_terms={"flux": Fraction(1, 2)}, holds_on=("h1",)
    )
    p2_bad = CausalDiamondPatch.try_create(
        "P2",
        (1, 2),
        DensityMatrix.from_diagonal_probs([Fraction(1), Fraction(0), Fraction(0), Fraction(0)]),
        boundary_terms={"flux": Fraction(3, 4)},
        holds_on=("h1",),
    )
    assert isinstance(p0_res, Ok) and isinstance(p1_res, Ok) and isinstance(p2_bad, Ok)
    effects = {"Z": _pauli_z(), "X": _pauli_x()}

    ov_ok = compute_overlap_terms(p0_res.value, p1_res.value, shared_effects=effects)
    assert isinstance(ov_ok, Ok)
    assert isinstance(ov_ok.value, OverlapTerms)
    assert ov_ok.value.is_compatible is True
    assert ov_ok.value.marginal_l1_distance == Fraction(0)
    assert ov_ok.value.pairing_l1_discrepancy == Fraction(0)
    assert ov_ok.value.boundary_mismatches == ()
    assert len(ov_ok.value.observer_pairings) == 2

    ov_bad = compute_overlap_terms(p0_res.value, p2_bad.value, shared_effects=effects)
    assert isinstance(ov_bad, Ok)
    assert ov_bad.value.is_compatible is False
    assert ov_bad.value.marginal_l1_distance > 0
    assert ov_bad.value.pairing_l1_discrepancy > 0
    assert ov_bad.value.boundary_mismatches == (("flux", Fraction(1, 2), Fraction(3, 4)),)

    net_res = PatchNetwork.try_from_patches([p0_res.value, p1_res.value], shared_effects=effects)
    assert isinstance(net_res, Ok)
    nerve_res = net_res.value.to_overlap_nerve_presheaf()
    assert isinstance(nerve_res, Ok)
    presheaf, nerve_edges = nerve_res.value
    assert len(presheaf.assigned_events()) == 3
    assert len(nerve_edges) == 2
    h1_res = CechCohomology(presheaf).try_cech_h1_dimension()
    assert isinstance(h1_res, Ok) and h1_res.value == 0


def test_glue_lp_residual_compatible_and_phase_mismatch() -> None:
    ket_plus = _ket_plus_density()
    ket_minus = _ket_minus_density()
    p0 = CausalDiamondPatch.try_create("P0", (0,), ket_plus)
    p1 = CausalDiamondPatch.try_create("P1", (0,), ket_plus)
    p_opp = CausalDiamondPatch.try_create("P_opp", (0,), ket_minus)
    assert isinstance(p0, Ok) and isinstance(p1, Ok) and isinstance(p_opp, Ok)

    net_compat = PatchNetwork.try_from_patches([p0.value, p1.value])
    assert isinstance(net_compat, Ok)
    glue_ok = compute_glue_lp_residual(net_compat.value)
    assert isinstance(glue_ok, Ok)
    assert isinstance(glue_ok.value, GlueResidualReceipt)
    assert glue_ok.value.phi_glue == Fraction(0)
    assert glue_ok.value.duality_gap == Fraction(0)
    assert glue_ok.value.is_certified is True
    assert glue_ok.value.is_globally_compatible is True
    assert glue_ok.value.pairwise_compatible is True

    net_phase = PatchNetwork.try_from_patches(
        [p0.value, p_opp.value], shared_effects={"X": _pauli_x()}
    )
    assert isinstance(net_phase, Ok)
    assert net_phase.value.overlaps[0].is_compatible is False
    glue_phase = compute_glue_lp_residual(net_phase.value)
    assert isinstance(glue_phase, Ok)
    assert glue_phase.value.phi_hermitian > 0
    assert glue_phase.value.phi_glue > 0
    assert glue_phase.value.duality_gap == Fraction(0)
    assert glue_phase.value.is_certified is True
    assert glue_phase.value.is_globally_compatible is False
    assert glue_phase.value.pairwise_compatible is False


def test_specker_three_patch_pairwise_compatible_globally_obstructed() -> None:
    half = Fraction(1, 2)
    anti = DensityMatrix.from_diagonal_probs([Fraction(0), half, half, Fraction(0)])
    p01 = CausalDiamondPatch.try_create("P01", (0, 1), anti)
    p12 = CausalDiamondPatch.try_create("P12", (1, 2), anti)
    p02 = CausalDiamondPatch.try_create("P02", (0, 2), anti)
    assert isinstance(p01, Ok) and isinstance(p12, Ok) and isinstance(p02, Ok)

    net_res = PatchNetwork.try_from_patches(
        [p01.value, p12.value, p02.value],
        shared_effects={"Z": _pauli_z()},
    )
    assert isinstance(net_res, Ok)
    glue_res = compute_glue_lp_residual(net_res.value)
    assert isinstance(glue_res, Ok)
    rep = glue_res.value
    assert rep.pairwise_compatible is True
    assert rep.cech_h1_betti == 1
    assert rep.phi_hermitian == Fraction(0)
    assert rep.phi_marginal == Fraction(2, 1)
    assert rep.phi_glue == Fraction(2, 1)
    assert rep.duality_gap == Fraction(0)
    assert rep.is_certified is True
    assert rep.is_globally_compatible is False
    assert all(abs(y) <= Fraction(1) for y in rep.marginal_dual_witness)
    assert sum(rep.optimal_global_weights, Fraction(0)) == Fraction(1)
    assert all(w >= 0 for w in rep.optimal_global_weights)


def test_global_candidates_convex_simplex_lp_and_cochain_l1_obstruction() -> None:
    p0 = CausalDiamondPatch.try_create("P0", (0,), _ket_plus_density())
    p1 = CausalDiamondPatch.try_create("P1", (1,), _ket_minus_density())
    assert isinstance(p0, Ok) and isinstance(p1, Ok)
    net_res = PatchNetwork.try_from_patches([p0.value, p1.value])
    assert isinstance(net_res, Ok)

    cand_good = DensityMatrix.from_amplitudes(
        [Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2), Fraction(-1, 2)]
    )
    cand_bad = DensityMatrix.from_diagonal_probs([1, 0, 0, 0])

    ok_glue = compute_glue_lp_residual(net_res.value, global_candidates=[cand_good, cand_bad])
    assert isinstance(ok_glue, Ok)
    assert ok_glue.value.phi_glue == Fraction(0)
    assert ok_glue.value.optimal_global_weights == (Fraction(1), Fraction(0))
    assert ok_glue.value.duality_gap == Fraction(0)

    bad_glue = compute_glue_lp_residual(net_res.value, global_candidates=[cand_bad])
    assert isinstance(bad_glue, Ok)
    assert bad_glue.value.phi_marginal > 0
    assert bad_glue.value.duality_gap == Fraction(0)
    assert bad_glue.value.is_globally_compatible is False

    events = [CausalEvent(0), CausalEvent(1), CausalEvent(2), CausalEvent(3)]
    crown = CausalSet.from_relations(events, [(0, 2), (0, 3), (1, 2), (1, 3)])
    cohom = CechCohomology(QuantumPresheaf(causal_set=crown))
    l1_res = cohom.try_cochain_l1_obstruction(
        {(0, 2): Fraction(1), (0, 3): Fraction(0), (1, 2): Fraction(0), (1, 3): Fraction(0)}
    )
    assert isinstance(l1_res, Ok)
    assert l1_res.value.primal_obj == Fraction(1)
    assert l1_res.value.duality_gap == Fraction(0)
    assert l1_res.value.is_certified is True
    assert l1_res.value.is_closed is False
    assert cohom.try_cochain_l1_obstruction({(0, 2): 1.0}).is_refusal()  # type: ignore[dict-item]


def test_observable_descent_and_horizon_capacity_deficit_bit_tiers() -> None:
    d0 = check_observable_descent({"s0": 0, "s1": 1}, {"s0": 10, "s1": 20})
    d1 = check_observable_descent({"s0": 0, "s1": 0}, {"s0": 10, "s1": 20})
    d2 = check_observable_descent(
        {"s0": 0, "s1": 0, "s2": 0, "s3": 0},
        {"s0": 1, "s1": 2, "s2": 3, "s3": 4},
    )
    assert isinstance(d0, Ok) and d0.value == (True, 0, None)
    assert isinstance(d1, Ok) and d1.value[0] is False and d1.value[1] == 1
    assert isinstance(d2, Ok) and d2.value[0] is False and d2.value[1] == 2

    assert check_observable_descent({}, {}).is_refusal()
    assert check_observable_descent({"a": 1}, {"b": 1}).is_refusal()
    assert check_observable_descent({"a": 1}, {"a": 1.5}).is_refusal()  # type: ignore[dict-item]

    p0 = CausalDiamondPatch.try_create("P0", (0,), _ket_plus_density())
    assert isinstance(p0, Ok)
    net = PatchNetwork.try_from_patches([p0.value])
    assert isinstance(net, Ok)
    cap_res = horizon_capacity_deficit(
        network=net.value,
        gram=[[1, 0], [0, 1]],
        product_count=1,
        observable_values={"a": 0, "b": 1, "c": 2, "d": 3},
        projection_map={"a": 0, "b": 0, "c": 0, "d": 0},
    )
    assert isinstance(cap_res, Ok)
    cap = cap_res.value
    assert isinstance(cap, HorizonCapacityReceipt)
    assert cap.schur_rank == 1
    assert cap.observable_bit_deficit == 2
    assert cap.min_additional_linear_terms == 1
    assert cap.min_additional_bits == 2
    assert cap.descent_possible_without_new_terms is False
    assert "schur_residual_terms:rank=1" in cap.required_supplies_terms
    assert "observable_fibre_terms:bits=2" in cap.required_supplies_terms

    assert horizon_capacity_deficit(
        network=net.value,
        gram=[[1, 0], [0, 1]],
        product_count=1,
        observable_values={"a": 0},
        projection_map=None,
    ).is_refusal()


def test_c12_descent_deficit_witness_and_vo_equality_hashability() -> None:
    wit_res = c12_descent_deficit_witness(include_complete_control=True)
    assert isinstance(wit_res, Ok)
    wit = wit_res.value
    assert isinstance(wit, C12DescentDeficitWitness)
    assert wit.authority_effect == "None"

    inc = wit.incomplete_receipt
    assert inc.schur_rank == 1
    assert inc.schur_trace == Fraction(5, 1)
    assert inc.min_additional_linear_terms == 1
    assert inc.min_additional_bits == 1
    assert inc.descent_possible_without_new_terms is False
    assert inc.glue_receipt.phi_glue == Fraction(0)

    c2_inc = wit.c2_incomplete_receipt
    assert c2_inc.schur_rank == 1
    assert c2_inc.schur_trace == Fraction(1, 1)
    assert c2_inc.min_additional_bits == 1
    assert c2_inc.descent_possible_without_new_terms is False

    c2_comp = wit.c2_completed_receipt
    assert c2_comp is not None
    assert c2_comp.schur_rank == 0
    assert c2_comp.schur_trace == Fraction(0, 1)
    assert c2_comp.min_additional_bits == 0
    assert c2_comp.descent_possible_without_new_terms is True

    specker = wit.specker_pairwise_compatible_receipt
    assert specker.pairwise_compatible is True
    assert specker.cech_h1_betti == 1
    assert specker.phi_hermitian == Fraction(0)
    assert specker.phi_marginal == Fraction(2, 1)
    assert specker.phi_glue == Fraction(2, 1)
    assert specker.duality_gap == Fraction(0)

    wit2_res = c12_descent_deficit_witness(include_complete_control=True)
    assert isinstance(wit2_res, Ok)
    assert wit == wit2_res.value
    assert hash(wit) == hash(wit2_res.value)

    class SubWitness(C12DescentDeficitWitness):
        pass

    sub = SubWitness(
        incomplete_receipt=wit.incomplete_receipt,
        c2_incomplete_receipt=wit.c2_incomplete_receipt,
        c2_completed_receipt=wit.c2_completed_receipt,
        specker_pairwise_compatible_receipt=wit.specker_pairwise_compatible_receipt,
    )
    assert wit != sub


@given(st.permutations([0, 1, 2]))
@settings(max_examples=10, deadline=None)
def test_patch_permutation_invariance_of_phi_glue_and_schur_rank(perm: list[int]) -> None:
    half = Fraction(1, 2)
    anti = DensityMatrix.from_diagonal_probs([Fraction(0), half, half, Fraction(0)])
    base_patches = [
        CausalDiamondPatch.try_create("P01", (0, 1), anti),
        CausalDiamondPatch.try_create("P12", (1, 2), anti),
        CausalDiamondPatch.try_create("P02", (0, 2), anti),
    ]
    patches = [res.value for res in base_patches if isinstance(res, Ok)]
    assert len(patches) == 3
    permuted = [patches[i] for i in perm]
    net_res = PatchNetwork.try_from_patches(permuted)
    assert isinstance(net_res, Ok)
    glue_res = compute_glue_lp_residual(net_res.value)
    assert isinstance(glue_res, Ok)
    assert glue_res.value.phi_glue == Fraction(2, 1)
    assert glue_res.value.duality_gap == Fraction(0)

    products = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(1), Fraction(0)],
    ]
    connected = [
        [Fraction(2), Fraction(1), Fraction(0)],
        [Fraction(2), Fraction(1), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(2)],
    ]
    perm_prod = [products[i] for i in perm]
    perm_conn = [connected[i] for i in perm]
    all_vecs = perm_prod + perm_conn
    gram = [
        [sum((x * y for x, y in zip(u, v, strict=True)), Fraction(0)) for v in all_vecs]
        for u in all_vecs
    ]
    cap_res = horizon_capacity_deficit(net_res.value, gram, 3)
    assert isinstance(cap_res, Ok)
    assert cap_res.value.schur_rank == 1
    assert cap_res.value.glue_receipt.phi_glue == Fraction(2, 1)


@pytest.mark.parametrize("bad_events", [0, True])
def test_compute_glue_lp_residual_refuses_invalid_bounds(bad_events: object) -> None:
    p0 = CausalDiamondPatch.try_create("P0", (0,), _ket_plus_density())
    assert isinstance(p0, Ok)
    net = PatchNetwork.try_from_patches([p0.value])
    assert isinstance(net, Ok)
    res = compute_glue_lp_residual(net.value, max_events=bad_events)  # type: ignore[arg-type]
    assert res.is_err() and res.is_refusal()


def test_global_candidates_enforces_boundary_terms_and_hermitian_certification() -> None:
    ket_plus = _ket_plus_density()
    p0_res = CausalDiamondPatch.try_create(
        "P0", (0,), ket_plus, boundary_terms={"flux": Fraction(1, 2)}
    )
    p1_res = CausalDiamondPatch.try_create(
        "P1", (0,), ket_plus, boundary_terms={"flux": Fraction(3, 4)}
    )
    p1_match_res = CausalDiamondPatch.try_create(
        "P1_match", (0,), ket_plus, boundary_terms={"flux": Fraction(1, 2)}
    )
    assert isinstance(p0_res, Ok) and isinstance(p1_res, Ok) and isinstance(p1_match_res, Ok)

    net_mismatch = PatchNetwork.try_from_patches([p0_res.value, p1_res.value])
    assert isinstance(net_mismatch, Ok)
    res_none = compute_glue_lp_residual(net_mismatch.value)
    res_cand = compute_glue_lp_residual(net_mismatch.value, global_candidates=[ket_plus])
    assert isinstance(res_none, Ok) and isinstance(res_cand, Ok)

    assert res_none.value.phi_hermitian == Fraction(1, 4)
    assert res_none.value.phi_glue == Fraction(1, 4)
    assert res_cand.value.phi_hermitian == Fraction(1, 4)
    assert res_cand.value.phi_marginal == Fraction(0)
    assert res_cand.value.phi_glue == Fraction(1, 4)
    assert res_cand.value.duality_gap == Fraction(0)
    assert res_cand.value.is_certified is True
    assert res_cand.value.pairwise_compatible is False
    assert res_cand.value.is_globally_compatible is False
    assert all(abs(y) <= Fraction(1) for y in res_cand.value.hermitian_dual_witness)

    net_match = PatchNetwork.try_from_patches([p0_res.value, p1_match_res.value])
    assert isinstance(net_match, Ok)
    res_match = compute_glue_lp_residual(net_match.value, global_candidates=[ket_plus])
    assert isinstance(res_match, Ok)
    assert res_match.value.phi_glue == Fraction(0)
    assert res_match.value.is_globally_compatible is True
    assert res_match.value.is_certified is True


def test_shared_effects_refused_uniformly_across_all_gluing_paths() -> None:
    ket_plus = _ket_plus_density()
    p0 = CausalDiamondPatch.try_create("P0", (0,), ket_plus)
    p1 = CausalDiamondPatch.try_create("P1", (1,), ket_plus)
    assert isinstance(p0, Ok) and isinstance(p1, Ok)

    assert compute_overlap_terms(
        p0.value, p1.value, shared_effects={"bad": "not_matrix"}  # type: ignore[dict-item]
    ).is_refusal()
    assert PatchNetwork.try_from_patches(
        [p0.value, p1.value], shared_effects={123: "bad"}  # type: ignore[dict-item]
    ).is_refusal()
    assert PatchNetwork.try_from_patches(
        [p0.value], shared_effects={"bad": "not_matrix"}  # type: ignore[dict-item]
    ).is_refusal()

    net_res = PatchNetwork.try_from_patches([p0.value, p1.value])
    assert isinstance(net_res, Ok)
    assert compute_glue_lp_residual(
        net_res.value, shared_effects={"bad": "not_matrix"}  # type: ignore[dict-item]
    ).is_refusal()
    assert compute_glue_lp_residual(
        net_res.value,
        global_candidates=[DensityMatrix.maximally_mixed(4)],
        shared_effects={"bad": "not_matrix"},  # type: ignore[dict-item]
    ).is_refusal()
    assert compute_glue_lp_residual(
        net_res.value, shared_effects=123  # type: ignore[arg-type]
    ).is_refusal()


def test_hostile_containers_str_splitting_unhashable_and_ragged_simplex_refusals() -> None:
    ket_plus = _ket_plus_density()
    assert CausalDiamondPatch.try_create(
        "P", (0,), ket_plus, holds_on="abc"  # type: ignore[arg-type]
    ).is_refusal()
    assert CausalDiamondPatch.try_create(
        "P", (0,), ket_plus, holds_on=123  # type: ignore[arg-type]
    ).is_refusal()
    assert CausalDiamondPatch.try_create(
        "P", (0,), ket_plus, boundary_terms=123  # type: ignore[arg-type]
    ).is_refusal()

    p0 = CausalDiamondPatch.try_create("P0", (0,), ket_plus)
    assert isinstance(p0, Ok)
    assert PatchNetwork.try_from_patches(
        [p0.value], supplied_terms="term"  # type: ignore[arg-type]
    ).is_refusal()
    assert PatchNetwork.try_from_patches(123).is_refusal()  # type: ignore[arg-type]
    assert PatchNetwork.try_from_patches(
        [p0.value], shared_effects=123  # type: ignore[arg-type]
    ).is_refusal()

    net = PatchNetwork.try_from_patches([p0.value])
    assert isinstance(net, Ok)
    assert compute_glue_lp_residual(
        net.value, global_candidates=123  # type: ignore[arg-type]
    ).is_refusal()
    assert compute_glue_lp_residual(
        net.value, global_candidates="abc"  # type: ignore[arg-type]
    ).is_refusal()

    assert check_observable_descent({"a": [1, 2]}, {"a": 1}).is_refusal()
    assert check_observable_descent(
        ["a"], ["b"]  # type: ignore[arg-type]
    ).is_refusal()

    ragged = _solve_simplex_marginal_l1(
        [[Fraction(1), Fraction(0)], [Fraction(0)]],
        [Fraction(1), Fraction(0)],
    )
    assert ragged.is_err() and ragged.is_refusal()
    assert ragged.error.code == "RAGGED_MATRIX"

    ov_default = OverlapTerms(patch_a="D0", patch_b="D1")
    assert ov_default.patch_a == "D0" and ov_default.is_compatible is True

    cs = CausalSet.from_relations([CausalEvent(0), CausalEvent(1)], [(0, 1)])
    cohom = CechCohomology(QuantumPresheaf(causal_set=cs))
    assert cohom.try_cochain_l1_obstruction(123).is_refusal()  # type: ignore[arg-type]


@pytest.mark.parametrize(
    "bad_rows",
    [
        [[1, 0], [0, 1]],
        [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]],
    ],
)
def test_non_gaussian_basic_matrix_effects_refused_with_invalid_effect(
    bad_rows: list[list[object]],
) -> None:
    bad_mat_res = BasicMatrix.from_rows(bad_rows)
    assert isinstance(bad_mat_res, Ok)
    bad_mat = bad_mat_res.value

    ket_plus = _ket_plus_density()
    pair_res = try_observer_pairing(bad_mat, ket_plus)  # type: ignore[arg-type]
    assert isinstance(pair_res, Err) and pair_res.is_refusal()
    assert pair_res.error.code == "INVALID_EFFECT"

    p0 = CausalDiamondPatch.try_create("P0", (0,), ket_plus)
    p1 = CausalDiamondPatch.try_create("P1", (0,), ket_plus)
    assert isinstance(p0, Ok) and isinstance(p1, Ok)

    ov_res = compute_overlap_terms(
        p0.value, p1.value, shared_effects={"E": bad_mat}  # type: ignore[dict-item]
    )
    assert isinstance(ov_res, Err) and ov_res.is_refusal()
    assert ov_res.error.code == "INVALID_EFFECT"

    net_bad_res = PatchNetwork.try_from_patches(
        [p0.value, p1.value], shared_effects={"E": bad_mat}  # type: ignore[dict-item]
    )
    assert isinstance(net_bad_res, Err) and net_bad_res.is_refusal()
    assert net_bad_res.error.code == "INVALID_EFFECT"

    net_ok_res = PatchNetwork.try_from_patches([p0.value, p1.value])
    assert isinstance(net_ok_res, Ok)

    glue_res = compute_glue_lp_residual(
        net_ok_res.value,
        global_candidates=[ket_plus],
        shared_effects={"E": bad_mat},  # type: ignore[dict-item]
    )
    assert isinstance(glue_res, Err) and glue_res.is_refusal()
    assert glue_res.error.code == "INVALID_EFFECT"
