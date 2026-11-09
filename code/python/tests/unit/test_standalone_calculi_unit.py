"""Unit tests for Standalone Calculi (Wave 5).

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from fractions import Fraction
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


def test_receipt_payload_digest():
    data = {"step": 1, "status": "OK"}
    digest = "611beadae0fb269fccc9c2a304d248c6849c589dd8f6e57dc072fc0902f3d869"
    assert verify_payload_digest(data, digest) is True
    assert verify_payload_digest(data, "wrong_digest") is False
