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
