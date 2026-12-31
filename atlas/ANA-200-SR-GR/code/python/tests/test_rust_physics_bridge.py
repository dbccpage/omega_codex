"""Integration, parity, and negative-control tests for the M3 Rust physics bridge.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import json
import os
from collections.abc import Sequence
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

from gr_l1.application.regge import (
    ExactLpQuotientAdapter,
    verify_cartan_regge_dfm_parity,
    verify_default_spin_structure_parity_witnesses,
    verify_exact_quotient_port_parity,
    verify_lorentz_boost_and_gram_excess_parity,
    verify_regge_4d_domain_parity,
    verify_regge_deficit_holonomy_and_simplicial_parity,
    verify_spin_structure_obstruction_parity,
)
from gr_l1.domain.ports import (
    ExactQuotientPort,
    LorentzBoostParityReceipt,
    PhysicsCratesBridgePort,
    RaveraDfmExecutionPort,
    Regge4DExecutionPort,
    RustSuiteExecutionPort,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result
from gr_l1.domain.solvers.exact_lp import ExactL1Result, solve_exact_l1_quotient_checked
from gr_l1.infrastructure.rust_bridge import (
    RustPhysicsCratesBridge,
    RustRegge4DBridge,
    default_ravera_dfm_dossier_path,
    default_regge_4d_receipt_path,
    load_and_verify_regge_4d_receipt,
    load_ravera_dfm_dossier_pillar9,
    parse_and_verify_finite_cli_qm122_json,
    parse_and_verify_ravera_dfm_json,
    parse_and_verify_regge_4d_json,
    resolve_rust_binary,
    run_live_finite_cli_qm122,
    run_live_ravera_dfm_pillar9,
    run_live_regge_4d_receipt,
    run_rust_crate_tests,
)


def _src_root() -> Path:
    return Path(__file__).resolve().parents[2] / "src" / "gr_l1"


def test_exact_quotient_port_protocol_and_adapter_parity() -> None:
    """ExactQuotientPort has no Any and ExactLpQuotientAdapter solves a non-trivial cycle."""
    ports_path = _src_root() / "domain" / "ports.py"
    ports_source = ports_path.read_text(encoding="utf-8")
    tree = ast.parse(ports_source, filename=str(ports_path))
    imported_names = {
        alias.name
        for node in ast.walk(tree)
        if isinstance(node, ast.ImportFrom)
        for alias in node.names
    }
    assert "Any" not in imported_names

    adapter: ExactQuotientPort = ExactLpQuotientAdapter()
    omega = (Fraction(1), Fraction(0), Fraction(0))
    d0 = (
        (Fraction(-1), Fraction(1)),
        (Fraction(0), Fraction(-1)),
        (Fraction(1), Fraction(0)),
    )
    res = verify_exact_quotient_port_parity(adapter, omega, d0)
    assert res.is_ok()
    assert res.value.primal_obj == Fraction(1)
    assert res.value.duality_gap == Fraction(0)
    assert res.value.is_certified is True

    bad_res = adapter.solve_exact_l1_quotient((Fraction(1),), ())
    assert bad_res.is_err() and bad_res.is_refusal()


def test_exact_quotient_port_rejects_a_valid_certificate_for_another_request() -> None:
    omega = (Fraction(1), Fraction(0), Fraction(0))
    d0 = (
        (Fraction(-1), Fraction(1)),
        (Fraction(0), Fraction(-1)),
        (Fraction(1), Fraction(0)),
    )

    class CachedPort:
        def solve_exact_l1_quotient(
            self, requested_omega: Sequence[Fraction], requested_d0: Sequence[Sequence[Fraction]],
        ) -> Result[ExactL1Result, DomainError]:
            return solve_exact_l1_quotient_checked((Fraction(0),) * 3, requested_d0)

    cached = CachedPort().solve_exact_l1_quotient(omega, d0)
    assert isinstance(cached, Ok) and cached.value.is_closed
    refused = verify_exact_quotient_port_parity(CachedPort(), omega, d0)
    assert isinstance(refused, Err) and refused.is_refusal()


def test_exact_quotient_port_cross_checks_objectives_residual_and_closure() -> None:
    omega = (Fraction(1),)
    d0 = ((Fraction(0),),)
    honest = solve_exact_l1_quotient_checked(omega, d0)
    assert isinstance(honest, Ok)

    class Port:
        def __init__(self, result: ExactL1Result) -> None:
            self.result = result

        def solve_exact_l1_quotient(
            self, requested_omega: Sequence[Fraction], requested_d0: Sequence[Sequence[Fraction]],
        ) -> Result[ExactL1Result, DomainError]:
            return Ok(self.result)

    for tampered in (
        replace(honest.value, primal_residual=(Fraction(0),)),
        replace(honest.value, primal_obj=Fraction(0)),
        replace(honest.value, dual_obj=Fraction(0)),
        replace(honest.value, is_closed=True),
        replace(honest.value, weights=(Fraction(2),)),
        replace(honest.value, primal_obj=True),  # type: ignore[arg-type]
        replace(honest.value, dual_obj=1.0),  # type: ignore[arg-type]
        replace(honest.value, duality_gap=0.0),  # type: ignore[arg-type]
        replace(honest.value, primal_residual=(1.0,)),  # type: ignore[arg-type]
        replace(honest.value, weights=(True,)),  # type: ignore[arg-type]
    ):
        result = verify_exact_quotient_port_parity(Port(tampered), omega, d0)
        assert isinstance(result, Err)
        assert result.error.code == "EXACT_QUOTIENT_CERTIFICATE_MISMATCH"


def test_prebuilt_resolution_is_checkout_local(tmp_path: Path) -> None:
    main, worktree = tmp_path / "main", tmp_path / "worktree"
    worktree.mkdir()
    gitdir = main / ".git" / "worktrees" / "worktree"
    gitdir.mkdir(parents=True)
    (worktree / ".git").write_text(f"gitdir: {gitdir}\n", encoding="utf-8")
    name = "regge_4d.exe" if os.name == "nt" else "regge_4d"
    rel = Path("code/rust/target/debug") / name
    shared = main / rel
    shared.parent.mkdir(parents=True)
    shared.touch()
    assert resolve_rust_binary("regge_4d", worktree) is None
    local = worktree / rel
    local.parent.mkdir(parents=True)
    local.touch()
    assert resolve_rust_binary("regge_4d", worktree) == local


def test_regge_4d_fixture_and_live_execution_parity() -> None:
    """Fixture and live omega_general_relativity::regge_4d satisfy full Python parity."""
    fixture_res = load_and_verify_regge_4d_receipt()
    assert fixture_res.is_ok()
    fixture_parity = verify_regge_4d_domain_parity(fixture_res.value)
    assert fixture_parity.is_ok()
    report = fixture_parity.value
    assert report.s4_vertices == 32
    assert report.s4_pentatopes == 240
    assert report.s4_euler_characteristic == 2
    assert report.freudenthal_children == 16
    assert report.freudenthal_volume_sum == Fraction(1, 24)
    assert report.all_hinges_simple is True
    assert report.all_tetra_closures_vanish is True
    assert report.d3_d4_nilpotent is True
    assert report.pythagorean_holonomy_identity is True

    bridge: Regge4DExecutionPort = RustRegge4DBridge()
    live_res = bridge.execute_regge_4d()
    assert live_res.is_ok()
    assert live_res.value.source_mode == "cargo_run"
    live_parity = verify_regge_4d_domain_parity(live_res.value)
    assert live_parity.is_ok()
    assert live_parity.value == report


def test_regge_4d_parser_and_parity_negative_controls() -> None:
    """Mutated receipts, float/bool coercions, and S^4 mismatches fail closed."""
    raw = json.loads(default_regge_4d_receipt_path().read_text(encoding="utf-8"))

    float_mut = dict(raw)
    float_mut["flat_einstein_hilbert"] = 0.0
    assert parse_and_verify_regge_4d_json(json.dumps(float_mut)).is_err()

    bool_mut = dict(raw)
    bool_mut["holonomy_identity"] = "true"
    assert parse_and_verify_regge_4d_json(json.dumps(bool_mut)).is_err()

    auth_mut = dict(raw)
    auth_mut["authority_effect"] = "PROVED"
    auth_res = parse_and_verify_regge_4d_json(json.dumps(auth_mut))
    assert auth_res.is_err() and auth_res.error.code == "AUTHORITY_EFFECT_VIOLATION"

    assert parse_and_verify_regge_4d_json("").is_err()

    base_res = run_live_regge_4d_receipt(prefer_prebuilt=True, allow_cargo_run=True)
    assert base_res.is_ok()
    tampered = replace(base_res.value, closed_s4_pentatopes=241)
    parity_fail = verify_regge_4d_domain_parity(tampered)
    assert parity_fail.is_err() and parity_fail.error.code == "REGGE_4D_PARITY_MISMATCH"


def test_regge_4d_typed_receipt_cannot_contradict_replayed_or_recorded_checks() -> None:
    original = load_and_verify_regge_4d_receipt()
    assert isinstance(original, Ok)
    receipt = original.value
    assert verify_regge_4d_domain_parity(receipt).is_ok()
    for field in (
        "closed_s4_closure", "closed_s4_nondegenerate", "closed_s4_simple",
        "refinement_volume_conserved", "refinement_defect_bound_holds", "holonomy_identity",
        "manufactured_bound_accepts", "manufactured_bound_rejects",
    ):
        tampered = replace(receipt, **{field: False})  # type: ignore[arg-type]
        mutated = verify_regge_4d_domain_parity(tampered)
        assert isinstance(mutated, Err) and mutated.error.code == "REGGE_4D_PARITY_MISMATCH", field
    for field in ("closure", "nondegenerate", "simple"):
        pentatope = replace(receipt.orthogonal_pentatope, **{field: False})  # type: ignore[arg-type]
        mutated = verify_regge_4d_domain_parity(replace(receipt, orthogonal_pentatope=pentatope))
        assert isinstance(mutated, Err) and mutated.error.code == "REGGE_4D_PARITY_MISMATCH", field


def test_ravera_typed_receipt_cannot_contradict_pillar9_checks() -> None:
    original = load_ravera_dfm_dossier_pillar9()
    assert isinstance(original, Ok)
    receipt = original.value
    assert verify_cartan_regge_dfm_parity(receipt).is_ok()
    for field in (
        "all_nine_pillars_pass", "boost_preserves_minkowski_metric",
        "boost_velocity_addition_group_law_holds", "induced_spacetime_metric_lorentz_invariant",
        "dressed_levi_civita_connection_lorentz_invariant", "dressed_connection_metric_compatible",
        "artificial_hinge_holonomy_is_identity",
        "substantial_hinge_dressed_trace_matches_spin_trace",
        "discrete_bianchi_identity_holds_around_3cell",
    ):
        tampered = replace(receipt, **{field: False})  # type: ignore[arg-type]
        mutated = verify_cartan_regge_dfm_parity(tampered)
        assert isinstance(mutated, Err), field
        assert mutated.error.code == "CARTAN_REGGE_PARITY_MISMATCH", field


def test_ravera_dfm_pillar9_fixture_live_and_tfq1137_fence() -> None:
    """Ravera DFM dossier & live binary match Pillar 9 exact rationals with TFQ-1137 OPEN."""
    dossier_res = load_ravera_dfm_dossier_pillar9()
    assert dossier_res.is_ok()
    assert dossier_res.value.tfq_1137_open is True
    assert dossier_res.value.tfq_1137_status == "OPEN"
    assert dossier_res.value.substantial_hinge_boost_plane_trace == Fraction(10, 3)
    assert dossier_res.value.substantial_hinge_holonomy_trace == Fraction(16, 3)

    bridge: RaveraDfmExecutionPort = RustPhysicsCratesBridge()
    live_res = bridge.execute_ravera_dfm()
    assert live_res.is_ok()
    assert live_res.value.source_mode == "cargo_run"

    parity_res = verify_cartan_regge_dfm_parity(live_res.value)
    assert parity_res.is_ok()
    assert parity_res.value.tfq_1137_status == "OPEN"
    assert parity_res.value.errata_2026_10_21_respected is True
    assert parity_res.value.substantial_plane_trace == Fraction(10, 3)
    assert parity_res.value.substantial_holonomy_trace == Fraction(16, 3)


def test_ravera_dfm_negative_controls_and_upstream_test_path_fence() -> None:
    """Tampered TFQ-1137 fence, wrong traces, and unflagged dossier.rs test fail closed."""
    live_res = run_live_ravera_dfm_pillar9(prefer_prebuilt=True, allow_cargo_run=True)
    assert live_res.is_ok()

    closed_tfq = replace(live_res.value, tfq_1137_open=False, tfq_1137_status="CLOSED")
    fence_err = verify_cartan_regge_dfm_parity(closed_tfq)
    assert fence_err.is_err() and fence_err.is_refusal()
    assert fence_err.error.code == "TFQ_1137_FENCE_VIOLATION"

    raw = json.loads(default_ravera_dfm_dossier_path().read_text(encoding="utf-8"))
    raw["pillar9_cartan_regge_lorentz_tetrad_dfm"]["substantial_hinge_holonomy_trace"] = "17/3"
    trace_err = parse_and_verify_ravera_dfm_json(json.dumps(raw))
    assert trace_err.is_err() and trace_err.error.code == "RAVERA_DFM_INVARIANT_VIOLATION"

    blocked_test = run_rust_crate_tests("tfqm_ravera_dfm", lib_only=False)
    assert blocked_test.is_err() and blocked_test.is_refusal()
    assert blocked_test.error.code == "UPSTREAM_TEST_PATH_BLOCKED"

    lib_test = RustPhysicsCratesBridge().run_ravera_dfm_lib_tests()
    assert lib_test.is_ok()
    assert lib_test.value.exit_code == 0


def test_omega_general_relativity_crate_tests_and_holonomy_parity() -> None:
    """Live omega_general_relativity tests pass and holonomy/simplicial parity holds."""
    suite_port: RustSuiteExecutionPort = RustPhysicsCratesBridge()
    cargo_res = suite_port.run_omega_gr_tests()
    assert cargo_res.is_ok()
    assert cargo_res.value.exit_code == 0
    assert cargo_res.value.passed_count >= 119
    assert cargo_res.value.failed_count == 0

    hol_res = verify_regge_deficit_holonomy_and_simplicial_parity()
    assert hol_res.is_ok()
    assert hol_res.value.deficit_receipt.deficit_turn == Fraction(1, 5)
    assert hol_res.value.deficit_receipt.d2_d1_nilpotent is True
    assert hol_res.value.deficit_receipt.boundary_turn_trivial is True
    assert hol_res.value.bivector_boundary_zero is True
    assert hol_res.value.cayley_so3_orthogonal is True
    assert hol_res.value.cayley_so4_orthogonal is True
    assert hol_res.value.noncommuting_so4_word_identity is True

    bad_turns = verify_regge_deficit_holonomy_and_simplicial_parity(
        dihedral_turns=(Fraction(1, 2), Fraction(1, 4), Fraction(1, 4))
    )
    assert bad_turns.is_err() and bad_turns.is_refusal()
    assert bad_turns.error.code == "INVALID_DIHEDRAL_TURNS"


def test_finite_cli_qm122_fail_closed_and_prebuilt_simplicial_parity() -> None:
    """finite_cli --qm122 verifies gravity checks when prebuilt and fails closed otherwise."""
    blocked = run_live_finite_cli_qm122(prefer_prebuilt=False, allow_cargo_build=False)
    assert blocked.is_err() and blocked.is_refusal()
    assert blocked.error.code == "RUST_CRATE_COMPILE_BLOCKED"

    bad_payload = {
        "source_commit": "deadbeef",
        "authority_effect": "None",
        "claim_count": 66,
        "gravity": {
            "authority_effect": "None",
            "checks": {
                "global_force_zero": False,
                "global_torque_zero": True,
                "four_dimensional_conservation": True,
                "angular_momentum_conservation": True,
                "regge_boundary_nilpotency": True,
                "four_dimensional_tetrad": True,
                "connections_isometric": True,
                "boundary_area_preserved": True,
                "master_nonnegative": True,
                "scalar_anomaly_definition": True,
                "evolution_isometric": True,
                "frozen_boundary_connections_preserved": True,
            },
            "bianchi": {"total_force": ["0", "0", "0"], "torque": [["0", "0", "0"]]},
        },
    }
    bad_parse = parse_and_verify_finite_cli_qm122_json(json.dumps(bad_payload))
    assert bad_parse.is_err() and bad_parse.error.code == "SIMPLICIAL_GRAV_CHECK_FAILED"

    gravity = bad_payload["gravity"]
    gravity["checks"]["global_force_zero"] = True
    bianchi = gravity["bianchi"]
    zero_row = ["0", "0", "0"]
    for torque in ([[]], [["0"]], [zero_row, zero_row], [zero_row, [], zero_row]):
        bianchi["torque"] = torque
        bad_shape = parse_and_verify_finite_cli_qm122_json(json.dumps(bad_payload))
        assert isinstance(bad_shape, Err) and bad_shape.error.code == "MALFORMED_RECEIPT"

    bianchi["torque"] = [zero_row, zero_row, ["0", "1/2", "0"]]
    nonzero = parse_and_verify_finite_cli_qm122_json(json.dumps(bad_payload))
    assert isinstance(nonzero, Err) and nonzero.error.code == "BIANCHI_TORQUE_NONZERO"
    bianchi["torque"] = [zero_row] * 3
    parsed = parse_and_verify_finite_cli_qm122_json(json.dumps(bad_payload))
    assert isinstance(parsed, Ok)
    parity = verify_regge_deficit_holonomy_and_simplicial_parity(simplicial_receipt=parsed.value)
    assert isinstance(parity, Ok) and parity.value.qm122_gravity_verified is True

    prebuilt = resolve_rust_binary("finite_cli")
    if prebuilt is not None:
        bridge: PhysicsCratesBridgePort = RustPhysicsCratesBridge()
        qm122_res = bridge.run_finite_cli_qm122(prefer_prebuilt=True, allow_cargo_build=False)
        assert qm122_res.is_ok()
        assert qm122_res.value.claim_count >= 66
        parity_res = verify_regge_deficit_holonomy_and_simplicial_parity(
            simplicial_receipt=qm122_res.value
        )
        assert parity_res.is_ok()
        assert parity_res.value.qm122_gravity_verified is True


def test_spin_receipt_distinguishes_skipped_enumeration() -> None:
    identity = [[Fraction(i == j) for j in range(3)] for i in range(3)]
    for size in (12, 13, 16):
        result = verify_spin_structure_obstruction_parity(
            vertex_count=size,
            edges=[(i, (i + 1) % size) for i in range(size)],
            faces=[[(i, True) for i in range(size)]],
            rotations=[identity] * size,
        )
        assert isinstance(result, Ok)
        assert result.value.receipt.flat_lift_count == 1 << (size - 1)
        assert result.value.exhaustive_lift_match is (True if size == 12 else None)


def test_spin_structure_w2_parity_and_negative_controls() -> None:
    """Spin structure F_2 w_2 checks distinguish liftable vs obstructed SO(3) bundles."""
    witness_res = verify_default_spin_structure_parity_witnesses()
    assert witness_res.is_ok()
    liftable, obstructed = witness_res.value

    assert liftable.receipt.has_spin_structure is True
    assert liftable.receipt.flat_lift_count == 4
    assert liftable.receipt.gauge_class_count == 1
    assert liftable.exhaustive_lift_match is True
    assert liftable.spin2_baseline_order == 4

    assert obstructed.receipt.has_spin_structure is False
    assert obstructed.receipt.obstruction_bits == (True,)
    assert obstructed.receipt.flat_lift_count == 0
    assert obstructed.exhaustive_lift_match is True

    non_so3 = [[1, 0, 0], [0, 1, 0], [0, 0, -1]]
    bad_rot = verify_spin_structure_obstruction_parity(
        vertex_count=2,
        edges=[(0, 1)],
        faces=[],
        rotations=[non_so3],
    )
    assert bad_rot.is_err() and bad_rot.error.code == "IMPROPER_SO3_DET"

    r_345 = [
        [Fraction(3, 5), Fraction(-4, 5), Fraction(0)],
        [Fraction(4, 5), Fraction(3, 5), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    no_lift = verify_spin_structure_obstruction_parity(
        vertex_count=2,
        edges=[(0, 1)],
        faces=[],
        rotations=[r_345],
    )
    assert no_lift.is_err() and no_lift.error.code == "NO_RATIONAL_SPIN_LIFT"

    rx = [[1, 0, 0], [0, -1, 0], [0, 0, -1]]
    curved = verify_spin_structure_obstruction_parity(
        vertex_count=1,
        edges=[(0, 0)],
        faces=[[(0, True)]],
        rotations=[rx],
    )
    assert curved.is_err() and curved.error.code == "CURVED_FACE"


def test_lorentz_boost_class_iii_b_and_thomas_wigner_parity() -> None:
    """Class III(b) Gram trace excess, twin clock, and Thomas-Wigner 40/41 parity match."""
    res = verify_lorentz_boost_and_gram_excess_parity()
    assert res.is_ok()
    report = res.value
    receipt = report.receipt
    assert receipt.checked_betas == (
        Fraction(1, 2),
        Fraction(1, 3),
        Fraction(2, 3),
        Fraction(3, 5),
    )
    assert receipt.gram_excess_values[0] == Fraction(64, 9)
    assert receipt.thomas_wigner_cosine == Fraction(40, 41)
    assert receipt.thomas_wigner_sine == Fraction(9, 41)
    assert receipt.killing_boost_sq_trace == Fraction(2)
    assert receipt.killing_rot_sq_trace == Fraction(-2)
    assert report.null_frame_eigenvalues_match is True
    assert report.twin_clock_direct_tau == Fraction(10)
    assert report.twin_clock_detour_tau == Fraction(8)

    bad_receipt: LorentzBoostParityReceipt = replace(
        receipt,
        thomas_wigner_cosine=Fraction(39, 41),
    )
    mismatch = verify_lorentz_boost_and_gram_excess_parity(expected_receipt=bad_receipt)
    assert mismatch.is_err() and mismatch.error.code == "LORENTZ_RECEIPT_MISMATCH"


def test_m3_clean_architecture_and_tier_d_qm229_quarantine() -> None:
    """Verify M3 modules obey inward dependencies and exclude Tier D / QM-229 scaffolds."""
    src_root = _src_root()
    parity_path = src_root / "application" / "regge" / "rust_parity.py"
    parity_tree = ast.parse(parity_path.read_text(encoding="utf-8"), filename=str(parity_path))
    for node in ast.walk(parity_tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert not alias.name.startswith("gr_l1.infrastructure")
                assert not alias.name.startswith("gr_l1.entrypoints")
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert not node.module.startswith("gr_l1.infrastructure")
            assert not node.module.startswith("gr_l1.entrypoints")

    checked_paths = (
        src_root / "domain" / "ports.py",
        parity_path,
        src_root / "infrastructure" / "rust_bridge" / "regge_4d_receipt.py",
        src_root / "infrastructure" / "rust_bridge" / "physics_crates_bridge.py",
    )
    forbidden_tokens = (
        "bi_crossed_product",
        "spinor_field",
        "quantum_group_symmetry",
        "spectral_triple",
        "tetrad_formalism",
        "regge_gravity_ghz_chern",
        "QM-229",
    )
    for path in checked_paths:
        content = path.read_text(encoding="utf-8")
        for token in forbidden_tokens:
            assert token not in content
