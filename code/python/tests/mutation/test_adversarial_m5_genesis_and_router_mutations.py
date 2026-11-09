"""Mutation test: Adversarial tampering with Genesis swap diamonds, LP dual vectors, and router budgets.

AuthorityEffect: None; fail-closed verification.
"""

from fractions import Fraction
import pytest

from wdp.core import RefusalCode
from wdp.genesis_bridges import verify_swap_diamond, evaluate_future_horizon_compression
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
