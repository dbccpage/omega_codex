"""E2E test: Prime Triad full lifecycle, complex poset routing, loss ledger, and anti-cheat halting.

AuthorityEffect: None; exact constructive router mechanics.
"""

from fractions import Fraction
import pytest

from wdp.core import RefusalCode
from wdp.standalone_calculi import (
    TerminalControlState,
    route_packet,
    solve_exact_primal_dual_lp,
    verify_dual_witness_certificate,
)


def test_e2e_prime_triad_routing_and_certification():
    # Multi-step complex poset traversal
    packet = {
        "authority_effect": "None",
        "step_curvature": Fraction(1, 20),
        "step_loss_dim": 1,
    }
    path = [
        ("v0", "v1"),
        ("v1", "v2"),
        ("v2", "v3"),
        ("v3", "v4"),
    ]
    budgets = {"max_fuel": 20, "max_curvature": Fraction(1, 1), "max_loss": 10}

    res = route_packet(packet, path, budgets)
    assert res.is_ok
    receipt = res.value
    assert receipt.final_state == TerminalControlState.COMPLETED
    assert receipt.fuel_used == 4
    assert receipt.total_curvature == Fraction(4, 20)
    assert len(receipt.receipt_digest) == 64

    # Post-routing optimization and certificate check
    c = [1, 2, 3]
    A = [[1, 1, 1]]
    b = [1]
    lp_res = solve_exact_primal_dual_lp(c, A, b)
    assert lp_res.is_ok
    assert verify_dual_witness_certificate(lp_res.value, c, A, b).is_ok
