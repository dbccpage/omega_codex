"""Mutation test: Adversarial tampering with Genesis swap diamonds, LP dual vectors, and router budgets.

AuthorityEffect: None; fail-closed verification.
"""

from fractions import Fraction
import pytest

from wdp.core import RefusalCode
from wdp.genesis_bridges import (
    verify_swap_diamond,
    evaluate_future_horizon_compression,
    CausalSwapSystem,
)
from wdp.standalone_calculi import (
    DualWitnessCertificate,
    verify_dual_witness_certificate,
    route_packet,
)


def test_tampered_swap_diamond_curl():
    # Non-zero curl: path1 cost 1 != path2 cost 2
    receipt = {
        "p_uv1": Fraction(1, 1),
        "p_v1w": Fraction(0, 1),
        "p_uv2": Fraction(1, 1),
        "p_v2w": Fraction(1, 1),
    }
    res = verify_swap_diamond(receipt)
    assert not res.is_ok
    assert res.code == RefusalCode.CERTIFICATE_MISMATCH


def test_tampered_dual_lp_vector_refused():
    c = [1, 2]
    A = [[1, 1]]
    b = [1]
    # Infeasible dual vector y = 5 (since y <= 1 is required)
    tampered_cert = DualWitnessCertificate(
        primal_x=(Fraction(1, 1), Fraction(0, 1)),
        dual_y=(Fraction(5, 1),),
        primal_cost=Fraction(1, 1),
        dual_cost=Fraction(5, 1),
        duality_gap_zero=False,
        complementary_slackness=False,
    )
    res = verify_dual_witness_certificate(tampered_cert, c, A, b)
    assert not res.is_ok
    assert res.code == RefusalCode.CERTIFICATE_MISMATCH


def test_horizon_compression_over_boundary_refused():
    # T = 5 > 2h = 4
    res = evaluate_future_horizon_compression([3, 2], h=2)
    assert not res.is_ok
    assert res.code == RefusalCode.SCOPE_VIOLATION


def test_tampered_poset_swap_cycle_creation():
    """Mutation test: verify that attempting a swap between comparable chain elements is blocked."""
    sys_chain = CausalSwapSystem(
        events=("e1", "e2", "e3"),
        precedences=(("e1", "e2"), ("e2", "e3")),
    )
    # e1 and e3 are comparable; swapping them would create e3 -> e1 and cycle e1 -> e2 -> e3 -> e1
    assert sys_chain.is_incomparable("e1", "e3") is False
    assert sys_chain.is_incomparable("e3", "e1") is False


def test_tampered_router_stuttering_cycle_mutation():
    """Mutation test: inject loop and disconnected paths into router."""
    packet = {"authority_effect": "None", "step_curvature": Fraction(1, 10)}
    budgets = {"max_fuel": 10, "max_curvature": Fraction(10, 1), "max_loss": 10}

    # Stuttering self-loop
    res_loop = route_packet(packet, [("x", "x")], budgets)
    assert not res_loop.is_ok
    assert res_loop.code == RefusalCode.NOT_RETAINED

    # Disconnected transition
    res_disc = route_packet(packet, [("x", "y"), ("z", "w")], budgets)
    assert not res_disc.is_ok
    assert res_disc.code == RefusalCode.INVALID_INPUT
