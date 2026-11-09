"""Unit tests for Standalone Calculi (Wave 5).

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import pytest

from wdp.core import RefusalCode
from wdp.standalone_calculi import (
    TerminalControlState,
    LossLedger,
    PrimeTriadReceipt,
    route_packet,
    solve_exact_primal_dual_lp,
    verify_dual_witness_certificate,
    verify_lean_receipt_json,
    verify_payload_digest,
    audit_lean_axiom_file,
)
from wdp.standalone_calculi.prime_triad_router import (
    RelativeStatus,
    route_relative_status,
    verify_relative_status_routing,
)
from wdp.standalone_calculi.witnessed_reasoning import (
    HornRule,
    HornTheory,
    FiniteRule,
    FiniteTheory,
    IndexStep,
    ProofCertificate,
    ModelCertificate,
    compute_derivable_closure,
    check_model,
    verify_checked_trace,
    verify_horn_closure_soundness_and_completeness,
    verify_report_collision_obstruction,
    check_step,
    replay_steps,
    check_proof_certificate,
    check_countermodel_certificate,
    build_graph_theory,
    d1_boundary,
    d2_boundary,
    betti_number,
    incidence_reading,
    verify_triangle_incidence_and_betti,
    encode2,
    decode2,
    bare2_cost,
    guarded2_cost,
    verify_retraction_tower_and_pullback_reuse,
    compose_relational_update,
    verify_coordinate_retention_vs_overwrite,
    verify_observer_lift_fiber_compatibility,
    verify_local_recoverability_and_no_signalling,
    verify_kraus_instrument_adapter,
    verify_tolerance_adapter_repair,
)


def test_prime_triad_completed_routing():
    packet = {
        "authority_effect": "None",
        "step_curvature": Fraction(1, 10),
        "step_loss_dim": 1,
    }
    path = [("root", "node1"), ("node1", "node2")]
    budgets = {"max_fuel": 10, "max_curvature": Fraction(5, 1), "max_loss": 10}

    res = route_packet(packet, path, budgets)
    assert res.is_ok
    receipt = res.value
    assert receipt.final_state == TerminalControlState.COMPLETED
    assert receipt.fuel_used == 2
    assert receipt.total_curvature == Fraction(2, 10)


def test_prime_triad_anti_cheat_halting_laws():
    # Law 1: Curvature budget depletion
    packet = {"authority_effect": "None", "step_curvature": Fraction(3, 1)}
    path = [("n1", "n2"), ("n2", "n3")]
    budgets = {"max_fuel": 10, "max_curvature": Fraction(2, 1), "max_loss": 10}
    res_curv = route_packet(packet, path, budgets)
    assert not res_curv.is_ok
    assert res_curv.code == RefusalCode.BUDGET_EXHAUSTED

    # Law 3: Loop trap
    packet_loop = {"authority_effect": "None", "step_curvature": Fraction(1, 10)}
    path_loop = [("n1", "n2"), ("n2", "n1"), ("n1", "n3")]
    res_loop = route_packet(packet_loop, path_loop, budgets)
    assert not res_loop.is_ok
    assert res_loop.code == RefusalCode.NOT_RETAINED

    # Law 5: Authority Laundering Rejection
    packet_auth = {"authority_effect": "PROVED"}
    res_auth = route_packet(packet_auth, path[:1], budgets)
    assert not res_auth.is_ok
    assert res_auth.code == RefusalCode.SCOPE_VIOLATION


def test_exact_primal_dual_lp_solver():
    # min x1 + 2 x2 s.t. x1 + x2 = 1, x1, x2 >= 0
    # Optimal at x1 = 1, x2 = 0, cost = 1
    # Dual: max y s.t. y <= 1, y <= 2 -> optimal y = 1, cost = 1
    c = [1, 2]
    A = [[1, 1]]
    b = [1]

    res = solve_exact_primal_dual_lp(c, A, b)
    assert res.is_ok
    cert = res.value
    assert cert.primal_cost == Fraction(1, 1)
    assert cert.dual_cost == Fraction(1, 1)
    assert cert.duality_gap_zero is True
    assert cert.complementary_slackness is True

    # Verify certificate independently
    v_res = verify_dual_witness_certificate(cert, c, A, b)
    assert v_res.is_ok
    assert v_res.value is True


def test_prime_triad_loop_trap_self_loop():
    """Bug 1A: Immediate self-loop [('n1', 'n1')] must be halted by Law 3."""
    packet = {"authority_effect": "None", "step_curvature": Fraction(1, 10)}
    budgets = {"max_fuel": 10, "max_curvature": Fraction(10, 1), "max_loss": 10}
    res = route_packet(packet, [("n1", "n1")], budgets)
    assert not res.is_ok
    assert res.code == RefusalCode.NOT_RETAINED
    assert "Loop trap detected at node 'n1'" in res.message


def test_prime_triad_loop_trap_2cycle_and_kcycle_completion():
    """Bug 1B: Closed cycles [('n1', 'n2'), ('n2', 'n1')] must be halted upon completion."""
    packet = {"authority_effect": "None", "step_curvature": Fraction(1, 10)}
    budgets = {"max_fuel": 10, "max_curvature": Fraction(10, 1), "max_loss": 10}

    # 2-cycle
    res_2 = route_packet(packet, [("n1", "n2"), ("n2", "n1")], budgets)
    assert not res_2.is_ok
    assert res_2.code == RefusalCode.NOT_RETAINED
    assert "Loop trap detected at node 'n1'" in res_2.message

    # 4-cycle
    path_4 = [("a", "b"), ("b", "c"), ("c", "d"), ("d", "a")]
    res_4 = route_packet(packet, path_4, budgets)
    assert not res_4.is_ok
    assert res_4.code == RefusalCode.NOT_RETAINED
    assert "Loop trap detected at node 'a'" in res_4.message


def test_prime_triad_disconnected_path_transition_rejected():
    """Bug 1C: Disconnected path transitions (v_i != u_{i+1}) must be refused."""
    packet = {"authority_effect": "None", "step_curvature": Fraction(1, 10)}
    budgets = {"max_fuel": 10, "max_curvature": Fraction(10, 1), "max_loss": 10}
    res = route_packet(packet, [("A", "B"), ("C", "D")], budgets)
    assert not res.is_ok
    assert res.code == RefusalCode.INVALID_INPUT
    assert "Disconnected path transition from 'B' to 'C'" in res.message


def test_prime_triad_float_input_firewall():
    """Bug 1D: Float inputs must be returned as typed Refused(INVALID_INPUT)."""
    packet_float = {"authority_effect": "None", "step_curvature": 0.5}
    budgets = {"max_fuel": 10, "max_curvature": Fraction(10, 1), "max_loss": 10}
    res = route_packet(packet_float, [("n1", "n2")], budgets)
    assert not res.is_ok
    assert res.code == RefusalCode.INVALID_INPUT

    # Float in budgets
    packet_ok = {"authority_effect": "None", "step_curvature": Fraction(1, 10)}
    res_b = route_packet(packet_ok, [("n1", "n2")], {"max_fuel": 10.5})
    assert not res_b.is_ok
    assert res_b.code == RefusalCode.INVALID_INPUT


def test_exact_primal_dual_lp_infeasible_scope_violation():
    """Bug 2B: Infeasible LP must be refused with SCOPE_VIOLATION rather than UNBOUNDED."""
    c = [1, 1]
    A = [[1, 1]]
    b = [-1]  # x1 + x2 = -1, x >= 0 is strictly infeasible
    res = solve_exact_primal_dual_lp(c, A, b)
    assert not res.is_ok
    assert res.code == RefusalCode.SCOPE_VIOLATION
    assert "strictly infeasible" in res.message


def test_exact_primal_dual_lp_overconstrained_system():
    """Bug 2C: Over-constrained system (m > n) with consistent equations must solve optimally."""
    c = [1]
    A = [[1], [2]]
    b = [1, 2]  # x1 = 1, 2*x1 = 2 -> unique solution x1 = 1
    res = solve_exact_primal_dual_lp(c, A, b)
    assert res.is_ok
    cert = res.value
    assert cert.primal_x == (Fraction(1, 1),)
    assert cert.primal_cost == Fraction(1, 1)
    assert cert.duality_gap_zero is True
    assert cert.complementary_slackness is True
    assert verify_dual_witness_certificate(cert, c, A, b).is_ok


def test_exact_primal_dual_lp_beale_cycling_blands_rule():
    """Verify that Bland's rule avoids cycling on Beale's tableau."""
    # Beale's LP over Fraction
    c = [Fraction(-3, 4), Fraction(20, 1), Fraction(-1, 2), Fraction(6, 1), 0, 0, 0]
    A = [
        [Fraction(1, 4), Fraction(-8, 1), Fraction(-1, 1), Fraction(9, 1), 1, 0, 0],
        [Fraction(1, 2), Fraction(-12, 1), Fraction(-1, 2), Fraction(3, 1), 0, 1, 0],
        [0, 0, 1, 0, 0, 0, 1],
    ]
    b = [0, 0, 1]
    res = solve_exact_primal_dual_lp(c, A, b, max_pivots=100)
    assert res.is_ok
    cert = res.value
    assert cert.duality_gap_zero is True
    assert cert.complementary_slackness is True
    assert verify_dual_witness_certificate(cert, c, A, b).is_ok


def test_exact_primal_dual_lp_klee_minty_cube():
    """Verify exact simplex resolution on Klee-Minty cube (dim 3)."""
    c = [-100, -10, -1, 0, 0, 0]
    A = [
        [1, 0, 0, 1, 0, 0],
        [20, 1, 0, 0, 1, 0],
        [200, 20, 1, 0, 0, 1],
    ]
    b = [1, 100, 10000]
    res = solve_exact_primal_dual_lp(c, A, b, max_pivots=100)
    assert res.is_ok
    cert = res.value
    assert cert.duality_gap_zero is True
    assert verify_dual_witness_certificate(cert, c, A, b).is_ok


def test_receipt_payload_digest():
    data = {"step": 1, "status": "OK"}
    digest = "611beadae0fb269fccc9c2a304d248c6849c589dd8f6e57dc072fc0902f3d869"
    assert verify_payload_digest(data, digest) is True
    assert verify_payload_digest(data, "wrong_digest") is False


def test_verify_lean_receipt_json_rejects_empty_and_unsigned_payloads(tmp_path: Path):
    """Recurrence test for Finding 5:
    - Empty JSON '{}' must fail verification.
    - Missing/empty sha256 digest must fail verification.
    - Tampered payload with digest removed must fail verification.
    - Unsigned or non-source-verified payload naming 'Fake.noProof' must never report
      'Fake.noProof' in theorems_verified.
    """
    # 1. Empty JSON {}
    empty_file = tmp_path / "empty.json"
    empty_file.write_text("{}", encoding="utf-8")
    res_empty = verify_lean_receipt_json(empty_file)
    assert not res_empty.is_ok
    assert res_empty.code == RefusalCode.INVALID_INPUT

    # 2. Missing sha256 digest with Fake.noProof
    unsigned_fake = tmp_path / "unsigned_fake.json"
    unsigned_fake.write_text(
        json.dumps({
            "authority_effect": "None",
            "payload": {"step": 1},
            "lean_theorems": ["Fake.noProof"],
        }),
        encoding="utf-8",
    )
    res_unsigned = verify_lean_receipt_json(unsigned_fake)
    assert not res_unsigned.is_ok
    assert res_unsigned.code == RefusalCode.CERTIFICATE_MISMATCH

    # 3. Empty sha256 digest
    empty_digest = tmp_path / "empty_digest.json"
    empty_digest.write_text(
        json.dumps({
            "authority_effect": "None",
            "payload": {"step": 1},
            "sha256": "",
        }),
        encoding="utf-8",
    )
    res_empty_digest = verify_lean_receipt_json(empty_digest)
    assert not res_empty_digest.is_ok
    assert res_empty_digest.code == RefusalCode.CERTIFICATE_MISMATCH

    # 4. Tampered payload with digest removed
    tampered_no_digest = tmp_path / "tampered_no_digest.json"
    tampered_no_digest.write_text(
        json.dumps({
            "authority_effect": "None",
            "payload": {"step": 999, "tampered": True},
        }),
        encoding="utf-8",
    )
    res_tampered = verify_lean_receipt_json(tampered_no_digest)
    assert not res_tampered.is_ok
    assert res_tampered.code == RefusalCode.CERTIFICATE_MISMATCH

    # 5. Validly signed payload naming 'Fake.noProof' keeps theorems_verified empty
    payload = {"step": 1, "status": "OK"}
    valid_sha = hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()
    signed_payload = tmp_path / "signed_payload.json"
    signed_payload.write_text(
        json.dumps({
            "authority_effect": "None",
            "payload": payload,
            "sha256": valid_sha,
            "lean_theorems": ["Fake.noProof"],
        }),
        encoding="utf-8",
    )
    res_signed = verify_lean_receipt_json(signed_payload)
    assert res_signed.is_ok
    rep_signed = res_signed.value
    assert rep_signed.valid is True
    assert rep_signed.digest_verified is True
    assert rep_signed.theorems_verified == ()
    assert rep_signed.declared_theorems == ("Fake.noProof",)

    # 6. Real source-bound Lean receipt verifies against on-disk .lean file
    repo_root = Path(__file__).resolve().parents[4]
    real_receipt = repo_root / "docs" / "po_dual_witness_zero_gap_verification.json"
    res_real = verify_lean_receipt_json(real_receipt, repo_root=repo_root)
    assert res_real.is_ok
    rep_real = res_real.value
    assert rep_real.valid is True
    assert rep_real.digest_verified is True
    # Integrity only: a source-hash match is not proof verification.
    assert rep_real.evidence == "source_integrity"
    assert rep_real.theorems_verified == ()
    assert "ProjectionObstruction.DualWitness.triangle_certificate_optimal" in rep_real.declared_theorems


def test_verify_lean_receipt_json_rejects_fabricated_proofs_and_authority_laundering(tmp_path: Path):
    """Finding 3 regression tests:
    1. 'namespace Fake axiom unsound : False theorem noProof : False := unsound end Fake' -> Refused
    2. Uncompilable proof body 'namespace Fake theorem bad : True := by nonExistentTactic end Fake' -> Refused
    3. Forged axiom footprint (theorem uses propext while receipt claims []) -> Refused
    4. 'authority_effect': 'Execute' on a source-bound receipt -> Refused
    """
    # 1. Custom axiom unsound : False
    fake_axiom_lean = tmp_path / "FakeAxiom.lean"
    fake_axiom_lean.write_text(
        "namespace Fake axiom unsound : False theorem noProof : False := unsound end Fake\n",
        encoding="utf-8",
    )
    fake_axiom_sha = hashlib.sha256(fake_axiom_lean.read_bytes()).hexdigest()
    fake_axiom_rec = tmp_path / "fake_axiom_receipt.json"
    fake_axiom_rec.write_text(
        json.dumps({
            "verified": True,
            "source": "FakeAxiom.lean",
            "source_sha256": fake_axiom_sha,
            "theorems_checked": 1,
            "allowed_axioms": ["propext"],
            "dependencies": {"Fake.noProof": []},
        }),
        encoding="utf-8",
    )
    res_axiom = verify_lean_receipt_json(fake_axiom_rec, repo_root=tmp_path)
    assert not res_axiom.is_ok
    assert res_axiom.code in (RefusalCode.SCOPE_VIOLATION, RefusalCode.CERTIFICATE_MISMATCH)

    # 2. Uncompilable proof body
    bad_body_lean = tmp_path / "BadBody.lean"
    bad_body_lean.write_text(
        "namespace Fake theorem bad : True := by nonExistentTactic end Fake\n",
        encoding="utf-8",
    )
    bad_body_sha = hashlib.sha256(bad_body_lean.read_bytes()).hexdigest()
    bad_body_rec = tmp_path / "bad_body_receipt.json"
    bad_body_rec.write_text(
        json.dumps({
            "verified": True,
            "source": "BadBody.lean",
            "source_sha256": bad_body_sha,
            "theorems_checked": 1,
            "allowed_axioms": ["propext"],
            "dependencies": {"Fake.bad": []},
        }),
        encoding="utf-8",
    )
    # Without a Lean checker the hash match is integrity only: nothing is laundered as proved.
    res_bad_body = verify_lean_receipt_json(bad_body_rec, repo_root=tmp_path)
    assert res_bad_body.is_ok
    assert res_bad_body.value.evidence == "source_integrity"
    assert res_bad_body.value.theorems_verified == ()

    def failing_checker(module: str) -> dict:
        raise RuntimeError("unknown tactic 'nonExistentTactic'")

    bad_body_lean4 = tmp_path / "lean4" / "BadBody.lean"
    bad_body_lean4.parent.mkdir(parents=True, exist_ok=True)
    bad_body_lean4.write_bytes(bad_body_lean.read_bytes())
    bad_body_rec4 = tmp_path / "bad_body_receipt4.json"
    bad_body_rec4.write_text(
        json.dumps({**json.loads(bad_body_rec.read_text(encoding="utf-8")), "source": "lean4/BadBody.lean"}),
        encoding="utf-8",
    )
    res_bad_checked = verify_lean_receipt_json(bad_body_rec4, repo_root=tmp_path, lean_checker=failing_checker)
    assert not res_bad_checked.is_ok
    assert res_bad_checked.code == RefusalCode.CERTIFICATE_MISMATCH

    # 3. Forged axiom footprint (theorem uses propext while receipt claims [])
    forged_ax_lean = tmp_path / "ForgedAxiom.lean"
    forged_ax_lean.write_text(
        "namespace Fake\ntheorem usesPropext (P Q : Prop) (h : P ↔ Q) : P = Q := propext h\nend Fake\n",
        encoding="utf-8",
    )
    forged_ax_sha = hashlib.sha256(forged_ax_lean.read_bytes()).hexdigest()
    forged_ax_rec = tmp_path / "forged_ax_receipt.json"
    forged_ax_rec.write_text(
        json.dumps({
            "verified": True,
            "source": "ForgedAxiom.lean",
            "source_sha256": forged_ax_sha,
            "theorems_checked": 1,
            "allowed_axioms": ["propext"],
            "dependencies": {"Fake.usesPropext": []},
        }),
        encoding="utf-8",
    )
    forged_lean4 = tmp_path / "lean4" / "ForgedAxiom.lean"
    forged_lean4.parent.mkdir(parents=True, exist_ok=True)
    forged_lean4.write_bytes(forged_ax_lean.read_bytes())

    def propext_census(module: str) -> dict:
        assert module == "ForgedAxiom"
        return {
            "verified": True,
            "source_sha256": forged_ax_sha,
            "theorems_checked": 1,
            "dependencies": {"Fake.usesPropext": ["propext"]},
        }

    forged_rec4 = tmp_path / "forged_ax_receipt4.json"
    forged_rec4.write_text(
        json.dumps({**json.loads(forged_ax_rec.read_text(encoding="utf-8")), "source": "lean4/ForgedAxiom.lean"}),
        encoding="utf-8",
    )
    res_forged_ax = verify_lean_receipt_json(forged_rec4, repo_root=tmp_path, lean_checker=propext_census)
    assert not res_forged_ax.is_ok
    assert res_forged_ax.code == RefusalCode.CERTIFICATE_MISMATCH
    assert "does not match" in res_forged_ax.message

    # The honest footprint ['propext'] is accepted as lean_checked through the checker
    honest_ax_rec = tmp_path / "honest_ax_receipt.json"
    honest_ax_rec.write_text(
        json.dumps({
            "verified": True,
            "source": "ForgedAxiom.lean",
            "source_sha256": forged_ax_sha,
            "theorems_checked": 1,
            "allowed_axioms": ["propext"],
            "dependencies": {"Fake.usesPropext": ["propext"]},
        }),
        encoding="utf-8",
    )
    honest_rec4 = tmp_path / "honest_ax_receipt4.json"
    honest_rec4.write_text(
        json.dumps({**json.loads(honest_ax_rec.read_text(encoding="utf-8")), "source": "lean4/ForgedAxiom.lean"}),
        encoding="utf-8",
    )
    res_honest = verify_lean_receipt_json(honest_rec4, repo_root=tmp_path, lean_checker=propext_census)
    assert res_honest.is_ok
    assert res_honest.value.evidence == "lean_checked"
    assert "Fake.usesPropext" in res_honest.value.theorems_verified

    # 4. authority_effect: Execute on a source-bound receipt -> Refused
    repo_root = Path(__file__).resolve().parents[4]
    real_receipt_data = json.loads(
        (repo_root / "docs" / "primitive_difference_verification.json").read_text(encoding="utf-8")
    )
    real_receipt_data["authority_effect"] = "Execute"
    exec_rec = tmp_path / "exec_source_bound.json"
    exec_rec.write_text(json.dumps(real_receipt_data), encoding="utf-8")
    res_exec = verify_lean_receipt_json(exec_rec, repo_root=repo_root)
    assert not res_exec.is_ok
    assert res_exec.code == RefusalCode.SCOPE_VIOLATION

    # 5. Block-comment token boundary: theorem/- comment -/hidden must be parsed as theorem hidden
    comment_lean = tmp_path / "CommentBound.lean"
    comment_lean.write_text(
        "namespace Fake\ntheorem ok : True := trivial\ntheorem/- inline -/hidden : True := trivial\nend Fake\n",
        encoding="utf-8",
    )
    comment_sha = hashlib.sha256(comment_lean.read_bytes()).hexdigest()
    comment_rec = tmp_path / "comment_bound_receipt.json"
    comment_rec.write_text(
        json.dumps({
            "verified": True,
            "source": "CommentBound.lean",
            "source_sha256": comment_sha,
            "theorems_checked": 1,
            "allowed_axioms": ["propext"],
            "dependencies": {"Fake.ok": []},
        }),
        encoding="utf-8",
    )
    res_comment = verify_lean_receipt_json(comment_rec, repo_root=tmp_path)
    assert not res_comment.is_ok
    assert res_comment.code == RefusalCode.CERTIFICATE_MISMATCH

    # 6. Direct import containing forbidden axiom -> Refused
    lean4_dir = tmp_path / "lean4" / "FakePkg"
    lean4_dir.mkdir(parents=True, exist_ok=True)
    imp_lean = lean4_dir / "BadImport.lean"
    imp_lean.write_text("namespace FakePkg\naxiom secretAxiom : False\nend FakePkg\n", encoding="utf-8")
    imp_sha = hashlib.sha256(imp_lean.read_bytes()).hexdigest()
    top_lean = lean4_dir / "TopMod.lean"
    top_lean.write_text(
        "import FakePkg.BadImport\nnamespace FakePkg\ntheorem topThm : True := trivial\nend FakePkg\n",
        encoding="utf-8",
    )
    top_sha = hashlib.sha256(top_lean.read_bytes()).hexdigest()
    imp_rec = tmp_path / "bad_import_receipt.json"
    imp_rec.write_text(
        json.dumps({
            "verified": True,
            "source": "lean4/FakePkg/TopMod.lean",
            "source_sha256": top_sha,
            "direct_imports": {"lean4/FakePkg/BadImport.lean": imp_sha},
            "theorems_checked": 1,
            "allowed_axioms": ["propext"],
            "dependencies": {"FakePkg.topThm": []},
        }),
        encoding="utf-8",
    )
    res_imp = verify_lean_receipt_json(imp_rec, repo_root=tmp_path)
    assert not res_imp.is_ok
    assert res_imp.code == RefusalCode.SCOPE_VIOLATION


def test_witnessed_reasoning_horn_closure_trace_and_collision():
    """Verify WitnessedReasoning (TFQ-0702) Horn closure, trace checker, and report collision."""
    empty_theory = HornTheory(universe=(0, 1, 2), facts=frozenset(), rules=())
    res_empty = verify_horn_closure_soundness_and_completeness(empty_theory)
    assert res_empty.is_ok and res_empty.value == frozenset()

    theory = HornTheory(
        universe=(0, 1, 2, 3),
        facts=frozenset({0}),
        rules=(
            HornRule(premises=(0,), conclusion=1),
            HornRule(premises=(0, 1), conclusion=2),
        ),
    )
    res_horn = verify_horn_closure_soundness_and_completeness(theory)
    assert res_horn.is_ok
    assert res_horn.value == frozenset({0, 1, 2})
    assert verify_checked_trace(theory, (0, 1, 2)) is True
    assert verify_checked_trace(theory, (1, 0, 2)) is False
    assert verify_checked_trace(theory, (0, 3)) is False

    # Report collision obstruction
    decodable_collision, pair = verify_report_collision_obstruction(
        worlds=(0, 1, 2),
        report_map=lambda w: w % 2,
        question_map=lambda w: w,
    )
    assert decodable_collision is False
    assert pair == (0, 2)

    # Constant question needs no injective report
    decodable_const, pair_const = verify_report_collision_obstruction(
        worlds=(0, 1, 2),
        report_map=lambda w: 0,
        question_map=lambda w: 42,
    )
    assert decodable_const is True
    assert pair_const is None


def test_executable_reasoning_proof_and_countermodel_exclusivity():
    """Verify ExecutableReasoning (TFQ-0691) step checking, replay, and verdict exclusivity."""
    ft = build_graph_theory(("v0", "v1", "v2", "v3"), ((0, 1), (1, 2)), 0)
    assert ft.is_valid()

    proof_cert = ProofCertificate(
        theory=ft,
        goal=2,
        steps=(
            IndexStep(conclusion=0, rule=None, premises=()),
            IndexStep(conclusion=1, rule=0, premises=(0,)),
            IndexStep(conclusion=2, rule=1, premises=(1,)),
        ),
    )
    assert check_proof_certificate(ft, 2, proof_cert) is True
    # Countermodel for reachable goal 2 must be rejected
    bad_model = ModelCertificate(theory=ft, goal=2, values=(True, True, False, False))
    assert check_countermodel_certificate(ft, 2, bad_model) is False

    # Valid countermodel for unreachable goal 3
    good_model = ModelCertificate(theory=ft, goal=3, values=(True, True, True, False))
    assert check_countermodel_certificate(ft, 3, good_model) is True
    bad_proof = ProofCertificate(
        theory=ft,
        goal=3,
        steps=(
            IndexStep(conclusion=0, rule=None, premises=()),
            IndexStep(conclusion=3, rule=0, premises=(0,)),
        ),
    )
    assert check_proof_certificate(ft, 3, bad_proof) is False


def test_genesis_incidence_rejection_reuse_relation_and_transfer_laws():
    """Verify GenesisIncidence (TFQ-0692), RejectionReuse (TFQ-0696),
    RelationLaws (TFQ-0697), and TransferLaws (TFQ-0701).
    """
    res_inc = verify_triangle_incidence_and_betti()
    assert res_inc.is_ok
    assert res_inc.value["cycle_betti"] == (1, 1)
    assert res_inc.value["filled_betti"] == (1, 0, 0)

    res_reuse = verify_retraction_tower_and_pullback_reuse(d_target=2)
    assert res_reuse.is_ok
    assert res_reuse.value["c0_cardinality"] == 9
    assert bare2_cost(1) == 56
    assert guarded2_cost(1, 8) == 33

    res_rel = verify_coordinate_retention_vs_overwrite()
    assert res_rel.is_ok
    assert res_rel.value["retained_decodable"] is True
    assert res_rel.value["overwritten_decodable"] is False

    z_rel = {(0, 1), (2, 3)}
    step_rel = {(1, 10), (3, 30)}
    upd = compose_relational_update(z_rel, step_rel, {10: 7, 30: 8}, observed_report=7)
    assert upd == {(0, 10)}

    # TransferLaws: unique answer vs shared-report abstention
    res_unique = verify_observer_lift_fiber_compatibility(
        states=(0, 1, 2, 3),
        queries=(0, 1),
        allowed_reports=lambda x, i: frozenset({(x + i) % 2}),
        visible_map=lambda x: x // 2,
        visible_target=0,
        queried_set=frozenset({0}),
        observed_partial_report={0: 0},
        question_map=lambda x: x,
    )
    assert res_unique.is_ok
    assert res_unique.value["compatible_states"] == (0,)
    assert res_unique.value["verified_answer"] == 0
    assert res_unique.value["abstain_required"] is False

    res_abstain = verify_observer_lift_fiber_compatibility(
        states=(0, 1),
        queries=(0,),
        allowed_reports=lambda x, i: frozenset({0, 1}),
        visible_map=lambda x: 0,
        visible_target=0,
        queried_set=frozenset({0}),
        observed_partial_report={0: 0},
        question_map=lambda x: x,
    )
    assert res_abstain.is_ok
    assert res_abstain.value["compatible_states"] == (0, 1)
    assert res_abstain.value["verified_answer"] is None
    assert res_abstain.value["abstain_required"] is True


def test_composition_instrument_routing_and_tolerance_adapters():
    """Verify Composition (TFQ-0688), InstrumentAdapter (TFQ-0694), Routing (TFQ-0698), and ToleranceAdapter (TFQ-0700)."""
    res_comp = verify_local_recoverability_and_no_signalling()
    assert res_comp.is_ok
    assert res_comp.value["dump_right_recoverable"] is False
    assert res_comp.value["no_signalling_ok"] is True

    res_inst = verify_kraus_instrument_adapter()
    assert res_inst.is_ok
    assert res_inst.value["same_effects"] is True
    assert res_inst.value["post_vectors_differ"] is True

    res_tol = verify_tolerance_adapter_repair()
    assert res_tol.is_ok
    assert res_tol.value["post_repair_defect"] == 0
    assert res_tol.value["l1_4_cost"] == res_tol.value["l1_2_defect"]

    res_route = verify_relative_status_routing()
    assert res_route.is_ok
    assert res_route.value["outside_profile_ne_refuted"] is True
    assert route_relative_status(False, True, True) == RelativeStatus.OUTSIDE_PROFILE
    assert route_relative_status(True, True, False) == RelativeStatus.REFUTED



