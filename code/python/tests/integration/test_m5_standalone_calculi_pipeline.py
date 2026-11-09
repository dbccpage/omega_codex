"""Integration test for Standalone Calculi pipeline (Wave 5).

AuthorityEffect: None; exact constructive calculi mechanics.
"""

from fractions import Fraction
import pytest

from wdp.standalone_calculi import (
    TerminalControlState,
    route_packet,
    solve_exact_primal_dual_lp,
    verify_dual_witness_certificate,
    verify_payload_digest,
)


def test_standalone_calculi_end_to_end_pipeline():
    # 1. Routing packet with curvature tracking
    packet = {
        "authority_effect": "None",
        "step_curvature": Fraction(1, 4),
        "step_loss_dim": 2,
    }
    path = [("root", "a"), ("a", "b"), ("b", "c")]
    budgets = {"max_fuel": 10, "max_curvature": Fraction(2, 1), "max_loss": 20}

    route_res = route_packet(packet, path, budgets)
    assert route_res.is_ok
    receipt = route_res.value
    assert receipt.final_state == TerminalControlState.COMPLETED
    assert receipt.total_curvature == Fraction(3, 4)

    # 2. Dual LP certification
    c = [2, 3]
    A = [[1, 2]]
    b = [4]
    lp_res = solve_exact_primal_dual_lp(c, A, b)
    assert lp_res.is_ok
    cert = lp_res.value
    assert cert.duality_gap_zero is True
    assert verify_dual_witness_certificate(cert, c, A, b).is_ok

    # 3. Payload cryptographic digest verification
    payload = {
        "path": list(path),
        "curvature": str(receipt.total_curvature),
        "primal_cost": str(cert.primal_cost),
    }
    import hashlib, json
    expected_digest = hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()
    assert verify_payload_digest(payload, expected_digest) is True
