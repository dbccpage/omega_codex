"""Phase 3-5 verification suite for gr_l1 (presheaf, holonomy, router, bridge, layout).

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import math
import tomllib
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

from gr_l1.application.ddc.cascade_solver import CascadeSolver
from gr_l1.application.ddc.router import QuotientDescentRouter
from gr_l1.domain.cochain.dual_certificate import (
    DivergenceFreeDual,
    PhiCertificate,
)
from gr_l1.domain.cochain.holonomy import (
    _random_u3,
    evaluate_su2_triangle_holonomy,
    verify_u3_gauge_d_invariance,
)
from gr_l1.domain.cochain.l1_seminorm import EdgeCochain
from gr_l1.domain.cochain.network import Network
from gr_l1.domain.cochain.presentation import AdmittedComplexV1
from gr_l1.domain.geometry.simplex import (
    regular_simplex_dihedral_angle,
    tetrahedron_dihedral_angle,
)
from gr_l1.domain.presheaf import (
    BasicMatrix,
    CausalEvent,
    CausalSet,
    CechCohomology,
    DecoherenceFunctional,
    DensityMatrix,
    DensityMatrixCandidate,
    GaussianRational,
    QuantumPresheaf,
    entrywise_l1_distance,
    schatten1_distance,
    try_observer_pairing,
    try_partial_trace_qubits,
)
from gr_l1.domain.regge.cauchy_sandwich import CauchySandwich4Complex
from gr_l1.infrastructure.rust_bridge.regge_4d_receipt import (
    load_and_verify_regge_4d_receipt,
    verify_orthogonal_pentatope_parity,
)


def test_quantum_presheaf_sorkin_i3_live_initial_state_and_refusals() -> None:
    """Verify exact Sorkin I_3 == 0, live initial_state coupling, and ROP refusals."""
    e0 = CausalEvent(0, (Fraction(0),))
    e1 = CausalEvent(1, (Fraction(1),))
    cs = CausalSet.from_relations((e0, e1), ((0, 1),))

    with pytest.raises(ValueError, match="positive int"):
        DensityMatrix.from_raw(dim=True, entries=(1,))
    with pytest.raises(TypeError, match="FLOAT_FORBIDDEN"):
        DensityMatrix.pure_state((1.0, 0.0))

    qp = (
        QuantumPresheaf(cs)
        .assign_state(e0, DensityMatrix.maximally_mixed(2))
        .assign_state(e1, DensityMatrix.maximally_mixed(3))
    )

    dim_refusal = qp.restriction(e1, e0)
    assert dim_refusal.is_err() and dim_refusal.is_refusal()
    assert dim_refusal.error.code == "INCOMPATIBLE_DIMENSION"

    order_refusal = qp.restriction(e0, e1)
    assert order_refusal.is_err() and order_refusal.is_refusal()
    assert order_refusal.error.code == "ORDER_VIOLATION"

    df_mismatch = DecoherenceFunctional(qp, DensityMatrix.pure_state((1, 0)))
    mismatch_res = df_mismatch.evaluate((e0, e1), (e0, e1))
    assert mismatch_res.is_err() and mismatch_res.is_refusal()
    assert mismatch_res.error.code == "INCOMPATIBLE_DIMENSION"

    proj0 = DensityMatrix.pure_state((1, 0))
    qp_matched = QuantumPresheaf(cs).assign_state(e0, proj0).assign_state(e1, proj0)
    df_zero = DecoherenceFunctional(qp_matched, DensityMatrix.pure_state((1, 0)))
    df_one = DecoherenceFunctional(qp_matched, DensityMatrix.pure_state((0, 1)))
    df_mixed = DecoherenceFunctional(qp_matched, DensityMatrix.maximally_mixed(2))
    val_zero = df_zero.evaluate((e0, e1), (e0, e1))
    val_one = df_one.evaluate((e0, e1), (e0, e1))
    val_mixed = df_mixed.evaluate((e0, e1), (e0, e1))
    assert val_zero.is_ok() and val_one.is_ok() and val_mixed.is_ok()
    assert val_zero.value == GaussianRational.one()
    assert val_one.value == GaussianRational.zero()
    assert val_mixed.value == GaussianRational(Fraction(1, 2), Fraction(0, 1))
    sorkin_rec = df_zero.try_sorkin_third_order((e0, e1), (e0,), (e1,))
    assert sorkin_rec.is_ok()
    assert sorkin_rec.value.i3_value == Fraction(0, 1)
    assert sorkin_rec.value.born_rule_postulated is True
    assert sorkin_rec.value.born_rule_derived is False
    assert df_zero.sorkin_third_order((e0, e1), (e0,), (e1,)) == Fraction(0, 1)

    unnorm = DensityMatrixCandidate.from_raw(dim=2, entries=(1, 0, 0, 1))
    unnorm_res = DecoherenceFunctional(qp, unnorm).evaluate((e0,), (e0,))
    assert unnorm_res.is_err() and unnorm_res.is_refusal()
    assert unnorm_res.error.code == "UNNORMALIZED_STATE"


def test_presheaf_unbounded_past_noncontiguous_trace_overlap_and_cech_h1() -> None:
    """Verify dim >= 16, non-contiguous qubit partial trace, overlap check, and Cech H^1."""
    events = tuple(CausalEvent(i) for i in range(4))
    chain_cs = CausalSet.from_relations(events, ((0, 1), (1, 2), (2, 3)))
    qp_chain = QuantumPresheaf(chain_cs, event_indexed_qubits=True)
    assert qp_chain.local_dimension(events[3]) == 16

    # Non-contiguous trace on 3-qubit state (0, 1, 2) -> keep (0, 2)
    ket_010 = DensityMatrix.pure_state((0, 0, 1, 0, 0, 0, 0, 0))
    traced_02 = try_partial_trace_qubits(ket_010, (0, 1, 2), (0, 2))
    assert traced_02.is_ok()
    assert traced_02.value == DensityMatrix.pure_state((1, 0, 0, 0))
    traced_1 = try_partial_trace_qubits(ket_010, (0, 1, 2), (1,))
    assert traced_1.is_ok()
    assert traced_1.value == DensityMatrix.pure_state((0, 1))

    # Hasse-compatible-but-overlap-infeasible on V-poset 0 -> 1, 0 -> 2
    v_events = (CausalEvent(0), CausalEvent(1), CausalEvent(2))
    v_cs = CausalSet.from_relations(v_events, ((0, 1), (0, 2)))
    ket_00 = DensityMatrix.pure_state((1, 0, 0, 0))
    ket_10 = DensityMatrix.pure_state((0, 0, 1, 0))
    qp_incompat = (
        QuantumPresheaf(v_cs, event_indexed_qubits=True)
        .assign_state(v_events[1], ket_00)
        .assign_state(v_events[2], ket_10)
    )
    overlap_res = qp_incompat.try_overlap_compatibility()
    assert overlap_res.is_ok() and overlap_res.value.is_compatible is False
    report_incomp = CechCohomology(qp_incompat).try_defect_report()
    assert report_incomp.is_ok()
    assert report_incomp.value.completeness_status == "INCOMPLETE_ASSIGNMENT"

    # Cech H^1 = 1 on hollow 4-crown {0<2, 0<3, 1<2, 1<3} vs 0 on 3-chain
    crown = tuple(CausalEvent(i) for i in range(4))
    crown_cs = CausalSet.from_relations(crown, ((0, 2), (0, 3), (1, 2), (1, 3)))
    coh_crown = CechCohomology(QuantumPresheaf(crown_cs), metric="hilbert_schmidt_sq")
    h1_dim = coh_crown.try_cech_h1_dimension()
    assert h1_dim.is_ok() and h1_dim.value == 1
    non_cobound = {(0, 2): 1, (0, 3): 0, (1, 2): 0, (1, 3): 0}
    assert coh_crown.try_is_1_cocycle(non_cobound).value is True
    assert coh_crown.try_is_1_coboundary(non_cobound).value is False

    coh_chain = CechCohomology(qp_chain)
    assert coh_chain.try_cech_h1_dimension().value == 0
    bad_cocycle = {(0, 1): 1, (1, 2): 1, (2, 3): 1, (0, 2): 0, (1, 3): 0, (0, 3): 0}
    assert coh_chain.try_is_1_cocycle(bad_cocycle).value is False

    eff_res = BasicMatrix.from_rows(
        [
            [GaussianRational.one(), GaussianRational.zero()],
            [GaussianRational.zero(), GaussianRational.zero()],
        ]
    )
    assert eff_res.is_ok()
    pairing = try_observer_pairing(eff_res.value, DensityMatrix.pure_state((1, 0)))
    assert pairing.is_ok() and pairing.value.expectation == GaussianRational.one()


def test_presheaf_schatten1_vs_entrywise_l1_norms() -> None:
    """Verify honest distinction between exact Schatten-1 trace distance and entrywise L1."""
    a = DensityMatrix.pure_state((1, 0))
    b = DensityMatrix.pure_state((0, 1))
    assert schatten1_distance(a, b) == Fraction(1, 1)
    assert entrywise_l1_distance(a, b) == Fraction(2, 1)

    e0, e1 = CausalEvent(0), CausalEvent(1)
    cs = CausalSet.from_relations((e0, e1), ((0, 1),))
    qp = (
        QuantumPresheaf(cs)
        .assign_state(e0, a)
        .assign_state(e1, DensityMatrix.maximally_mixed(4))
    )
    coh = CechCohomology(qp)
    assert Fraction(0, 1) <= coh.h1_obstruction() <= Fraction(1, 1)


def test_salvaged_holonomy_and_u3_gauge_invariance() -> None:
    """Verify SU(2) triangle holonomy, 9-DOF Haar U(3) sampling, and non-commuting invariance."""
    hol = evaluate_su2_triangle_holonomy()
    assert abs(hol.trace_loop) <= 2.0 + 1e-12
    assert 0.0 <= hol.alpha_eff <= np.pi
    assert hol.alpha_provenance_note == "external_arc_average_not_derived"

    rng = np.random.default_rng(7)
    u = _random_u3(rng)
    assert u.shape == (3, 3)
    assert np.linalg.norm(u.conj().T @ u - np.eye(3), ord="fro") < 1e-12
    assert abs(abs(np.linalg.det(u)) - 1.0) < 1e-12
    assert np.any(np.abs(np.imag(u - np.diag(np.diag(u)))) > 1e-3)

    inv = verify_u3_gauge_d_invariance(seed=17)
    assert inv.invariant_within_tol is True
    assert inv.difference < 1e-12
    assert inv.sampler_dof == 9
    assert inv.max_unitarity_err < 1e-12
    assert inv.alpha_provenance_note == "external_arc_average_not_derived"
    assert inv.authority_effect == "None"

    non_commuting = np.array(
        [
            [0.8 + 0.1j, 0.2 - 0.15j, 0.05j],
            [0.1 + 0.2j, 0.6 - 0.1j, 0.25],
            [-0.1j, 0.15 + 0.05j, 0.7 + 0.2j],
        ],
        dtype=complex,
    )
    inv_nc = verify_u3_gauge_d_invariance(seed=29, link_matrix=non_commuting)
    assert inv_nc.invariant_within_tol is True
    assert inv_nc.difference < 1e-12

    alpha_arc = 3.0 / math.pi
    assert abs((1.0 - alpha_arc**6) - (1.0 - alpha_arc**2)) > 0.04
    with pytest.raises(ValueError, match="not bool"):
        verify_u3_gauge_d_invariance(seed=True)


def test_router_level2_exact_l1_and_stateless_tape() -> None:
    """Verify Level-2 exact LP acceptance and fresh tape per execution."""
    d0 = np.array([[-1.0, 1.0], [1.0, -1.0]])
    d1 = np.zeros((0, 2))
    d0_ext = np.array([[-1.0, 1.0, 1.0], [1.0, -1.0, 1.0]])
    w = np.array([1.0, 1.0])

    router = QuotientDescentRouter(d0, d1)
    status1, tape1, res1 = router.route_and_execute(w, d0_ext=d0_ext, w_ext=w)
    status2, tape2, res2 = router.route_and_execute(w, d0_ext=d0_ext, w_ext=w)

    assert status1 == "LEVEL_2_EXTENSION"
    assert status2 == "LEVEL_2_EXTENSION"
    assert res1 == 0.0 and res2 == 0.0
    assert tape1 == tape2


def test_dual_witness_and_admitted_complex_negative_controls() -> None:
    """Refuse infeasible dual witnesses and non-nilpotent complex matrices."""
    b_mat = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
    bad_norm = DivergenceFreeDual.try_create(b_mat, np.array([1.05, 1.05, 1.05]))
    assert bad_norm.is_err() and bad_norm.is_refusal()

    bad_div = DivergenceFreeDual.try_create(b_mat, np.array([1.0, 0.0, 0.0]))
    assert bad_div.is_err() and bad_div.is_refusal()

    bad_complex = AdmittedComplexV1.try_create(
        d0=((-1, 1, 0), (0, -1, 1), (1, 0, -1)),
        d1=((1, 1, 0),),
    )
    assert bad_complex.is_err() and bad_complex.is_refusal()

    good_complex = AdmittedComplexV1.try_create(
        d0=((-1, 1, 0), (0, -1, 1), (1, 0, -1)),
        d1=((1, 1, 1),),
    )
    assert good_complex.is_ok()


def test_rust_regge_4d_receipt_verification_and_parity(tmp_path: Path) -> None:
    """Verify committed Rust fixture over Fraction and Python Cayley-Menger parity."""
    receipt_res = load_and_verify_regge_4d_receipt()
    assert receipt_res.is_ok()
    receipt = receipt_res.value
    assert receipt.orthogonal_pentatope.signed_volume == Fraction(1, 24)
    assert receipt.orthogonal_pentatope.volume_squared == Fraction(1, 576)
    assert receipt.closed_s4_pentatopes == 240

    parity = verify_orthogonal_pentatope_parity(receipt)
    assert parity.is_ok()
    assert abs(parity.value - 1.0 / 576.0) < 1e-12

    tampered = tmp_path / "bad_receipt.json"
    tampered.write_text(
        json.dumps(
            {
                "authority_effect": "None",
                "scalar": "BigRational",
                "float_arithmetic": False,
                "flat_einstein_hilbert": "0",
                "orthogonal_pentatope": {
                    "signed_volume": "1/24",
                    "volume_squared": "1/577",
                    "euler_characteristic": 1,
                    "closure": True,
                    "nondegenerate": True,
                    "simple": True,
                },
                "closed_s4": {"euler_characteristic": 2, "pentatopes": 240, "vertices": 32},
                "refinement": {"children": 16, "volume_conserved": True},
            }
        ),
        encoding="utf-8",
    )
    bad_res = load_and_verify_regge_4d_receipt(tampered)
    assert bad_res.is_err() and bad_res.is_refusal()


def test_code_directory_contains_zero_non_test_python_files() -> None:
    """Confirm Phase 2-5 migration left zero legacy .py modules directly in code/."""
    code_dir = Path(__file__).resolve().parents[1]
    remaining = sorted(p.name for p in code_dir.glob("*.py"))
    assert remaining == []


def test_pr591_finding1_cell_attachment_syncs_ddc_engine_network() -> None:
    """Finding 1: CascadeSolver and DDCEngine must stay synced on accepted cell attachment."""
    net = Network(
        nodes=[0, 1, 2],
        edges=[(0, 1), (1, 2), (0, 2)],
        faces=(),
    )
    cascade = CascadeSolver(net)
    receipt = cascade.solve(
        edge_values={(0, 1): 1.0, (1, 2): 1.0, (0, 2): -1.0},
        enable_cell_attachment=True,
    )
    assert receipt.attached_cells == [(0, 1, 2)]
    assert cascade.network.faces == ((0, 1, 2),)
    assert cascade.ddc_engine.network.faces == ((0, 1, 2),)
    assert receipt.terminal_status == "ExactCellAttached"
    assert receipt.final_residual_size == pytest.approx(0.0)
    assert receipt.is_solved() is True

    rejected_net = Network(nodes=[0, 1, 2], edges=[(0, 1), (1, 2)], faces=())
    rejected_cascade = CascadeSolver(rejected_net)
    attached, added = rejected_cascade.attach_normal_cell({(0, 1): 1.0, (1, 2): 1.0})
    assert attached is False and added is None
    assert rejected_cascade.network.faces == ()
    assert rejected_cascade.ddc_engine.network.faces == ()


def test_pr591_finding2_pyproject_declares_mandatory_runtime_dependencies() -> None:
    """Finding 2: Core runtime imports numpy, scipy, sympy are declared in pyproject.toml."""
    pyproject_path = Path(__file__).resolve().parents[2] / "pyproject.toml"
    data = tomllib.loads(pyproject_path.read_text(encoding="utf-8"))
    deps = set(data["project"]["dependencies"])
    assert {"numpy", "scipy", "sympy"}.issubset(deps)


def test_pr591_finding3_cech_cohomology_propagates_restriction_refusal() -> None:
    """Finding 3: CechCohomology must not turn refused restrictions into zero obstruction."""
    e0, e1 = CausalEvent(0), CausalEvent(1)
    cs = CausalSet.from_relations((e0, e1), ((0, 1),))
    qp = (
        QuantumPresheaf(cs)
        .assign_state(e0, DensityMatrix.maximally_mixed(2))
        .assign_state(e1, DensityMatrix.maximally_mixed(3))
    )
    coh = CechCohomology(qp)
    assert coh.try_coboundary_norm().is_err()
    h1_res = coh.try_h1_obstruction()
    assert h1_res.is_err() and h1_res.is_refusal()
    assert h1_res.error.code == "INCOMPATIBLE_DIMENSION"
    assert coh.try_is_classical().is_err()
    assert coh.try_decoherence_parameter().is_err()
    with pytest.raises(ValueError, match="INCOMPATIBLE_DIMENSION"):
        coh.h1_obstruction()


def test_pr591_finding4_admitted_complex_rejects_ragged_and_empty_matrices() -> None:
    """Finding 4: AdmittedComplexV1.try_create refuses ragged and empty matrices cleanly."""
    ragged_growing = AdmittedComplexV1.try_create([[0], [0, 1]], [[1, 1]])
    assert ragged_growing.is_err() and ragged_growing.is_refusal()

    ragged_shrinking = AdmittedComplexV1.try_create([[0, 0], [0]], [[1, 1]])
    assert ragged_shrinking.is_err() and ragged_shrinking.is_refusal()

    empty_d0_nonempty_d1 = AdmittedComplexV1.try_create([], [[1]])
    assert empty_d0_nonempty_d1.is_err() and empty_d0_nonempty_d1.is_refusal()

    both_empty = AdmittedComplexV1.try_create([], [])
    assert both_empty.is_err() and both_empty.is_refusal()

    faceless = AdmittedComplexV1.try_create([[-1, 1]], [])
    assert faceless.is_ok()


def test_pr591_finding5_receipt_rejects_coercions_and_violated_invariants(tmp_path: Path) -> None:
    """Finding 5: Rust receipt verifier enforces exact types and all advertised invariants."""
    valid_payload: dict[str, object] = {
        "authority_effect": "None",
        "classical_regge_action": "not_evaluated_transcendental_deficit",
        "scalar": "BigRational",
        "float_arithmetic": False,
        "flat_einstein_hilbert": "0",
        "holonomy_identity": True,
        "manufactured_bound_accepts": True,
        "manufactured_bound_rejects": True,
        "orthogonal_pentatope": {
            "signed_volume": "1/24",
            "volume_squared": "1/576",
            "euler_characteristic": 1,
            "closure": True,
            "nondegenerate": True,
            "simple": True,
        },
        "closed_s4": {
            "closure": True,
            "euler_characteristic": 2,
            "nondegenerate": True,
            "pentatopes": 240,
            "simple": True,
            "vertices": 32,
        },
        "refinement": {
            "children": 16,
            "defect_bound_holds": True,
            "flat_proxy": "0",
            "volume_conserved": True,
        },
    }

    valid_path = tmp_path / "valid_receipt.json"
    valid_path.write_text(json.dumps(valid_payload), encoding="utf-8")
    assert load_and_verify_regge_4d_receipt(valid_path).is_ok()

    ref_base = dict(valid_payload["refinement"])  # type: ignore[arg-type]
    s4_base = dict(valid_payload["closed_s4"])  # type: ignore[arg-type]
    bad_cases = [
        (
            "str_bool.json",
            {**valid_payload, "refinement": {**ref_base, "volume_conserved": "false"}},
        ),
        (
            "float_euler.json",
            {**valid_payload, "closed_s4": {**s4_base, "euler_characteristic": 2.9}},
        ),
        ("nonzero_flat.json", {**valid_payload, "flat_einstein_hilbert": "1/5"}),
        (
            "negative_counts.json",
            {**valid_payload, "closed_s4": {**s4_base, "pentatopes": -5}},
        ),
        (
            "false_closure.json",
            {
                **valid_payload,
                "orthogonal_pentatope": {
                    "signed_volume": "1/24",
                    "volume_squared": "1/576",
                    "euler_characteristic": 1,
                    "closure": False,
                    "nondegenerate": True,
                    "simple": True,
                },
            },
        ),
    ]
    for name, payload in bad_cases:
        p = tmp_path / name
        p.write_text(json.dumps(payload), encoding="utf-8")
        res = load_and_verify_regge_4d_receipt(p)
        assert res.is_err() and res.is_refusal(), f"Expected refusal for {name}"


def test_pr591_finding6_signed_zero_hashing_and_equality_contract() -> None:
    """Finding 6: Positive and negative zero arrays must compare equal and hash identically."""
    x = EdgeCochain(np.array([0.0]))
    y = EdgeCochain(np.array([-0.0]))
    assert x == y
    assert hash(x) == hash(y)
    assert len({x, y}) == 1

    b_mat = np.array([[1.0, -1.0], [-1.0, 1.0]])
    d_pos = DivergenceFreeDual.create(b_mat, np.array([0.0, -0.0]))
    d_neg = DivergenceFreeDual.create(b_mat, np.array([-0.0, 0.0]))
    assert d_pos == d_neg
    assert hash(d_pos) == hash(d_neg)


def test_carried_defect1_phi_certificate_rejects_fabricated_objectives() -> None:
    """Carried defect 1: PhiCertificate.verify() must reject fabricated objective values."""
    b_mat = np.array([[-1.0, 1.0, 0.0], [0.0, -1.0, 1.0], [1.0, 0.0, -1.0]])
    residual = EdgeCochain(np.array([1.0, 1.0, 1.0]))
    dual = DivergenceFreeDual.create(b_mat, np.array([1.0, 1.0, 1.0]))
    fabricated = PhiCertificate(phi1=0.0, residual=residual, dual=dual, dual_value=0.0, B=b_mat)
    assert fabricated.verify() is False


def test_carried_defect2_cauchy_slice_rejects_timelike_plane_with_spacelike_edges() -> None:
    """Carried defect 2: Induced tetrahedron Gram check catches timelike slice directions."""
    spatial_coords = {
        0: np.array([0.0, 0.0, 0.0]),
        1: np.array([1.0, 0.0, 0.0]),
        2: np.array([0.5, math.sqrt(3.0) / 2.0, 0.0]),
        3: np.array([0.5, math.sqrt(3.0) / 6.0, math.sqrt(2.0 / 3.0)]),
    }
    sandwich = CauchySandwich4Complex(
        spatial_vertices=spatial_coords,
        spatial_tetrahedra=[(0, 1, 2, 3)],
        dt=1.0,
        lapse={0: 1.0, 1: 1.0, 2: 1.0, 3: 1.0},
    )
    for v_top in sandwich.top_vertex_map.values():
        sandwich.lorentzian_complex.vertices[v_top] = np.array([10.0, 0.0, 0.0, 0.0])
    v0, v1, v2, v3 = (sandwich.top_vertex_map[k] for k in (0, 1, 2, 3))
    sandwich.lorentzian_complex.vertices[v0] = np.array([1.0, 0.0, 0.0, 0.0])
    sandwich.lorentzian_complex.vertices[v1] = np.array([1.0, 2.0, 0.0, 0.0])
    sandwich.lorentzian_complex.vertices[v2] = np.array([1.0, 1.0, 1.8, 0.0])
    # All 6 edges in slice 1 are spacelike, while internal direction slopes heavily into time
    sandwich.lorentzian_complex.vertices[v3] = np.array([2.5, 1.0, 0.6, 1.2])

    for i, j in ((v0, v1), (v0, v2), (v0, v3), (v1, v2), (v1, v3), (v2, v3)):
        assert sandwich.lorentzian_complex.is_spacelike((min(i, j), max(i, j))) is True
    assert sandwich.is_spacelike_slice(1) is False
    assert sandwich.is_cauchy_foliation() is False


def test_carried_defect3_tetrahedron_dihedral_angle_is_scale_invariant() -> None:
    """Carried defect 3: Regular tetrahedron dihedral angle is independent of length scale."""
    expected = regular_simplex_dihedral_angle(3)
    for scale in (1e-8, 1e-4, 1.0, 1e6):
        sq_len = scale * scale
        edges_sq = {(i, j): sq_len for i in range(4) for j in range(i + 1, 4)}
        theta = tetrahedron_dihedral_angle(edges_sq, (0, 1))
        assert abs(theta - expected) < 1e-12
