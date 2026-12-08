"""
Unit tests for PO-002 Part I Dashboard Blindness and Vector Receipts.
"""

from fractions import Fraction

import pytest
from dashboard_blindness import (
    apply_pair_stochastic_update,
    compute_incident_tally,
    make_3bit_even_parity_distribution,
    make_fair_independent_bits,
)


def test_fair_independent_bits():
    dist = make_fair_independent_bits(4)
    for i in range(4):
        m = dist.marginal_1(i)
        assert m["0"] == Fraction(1, 2)
        assert m["1"] == Fraction(1, 2)
    # Check edge receipt is zero
    r = dist.vector_edge_receipt(0, 1)
    for val in r.values():
        assert val == Fraction(0, 1)
    assert dist.edge_l1_receipt(0, 1) == Fraction(0, 1)
    assert dist.edge_total_variation(0, 1) == Fraction(0, 1)


def test_pair_stochastic_update_eps_half():
    # 4 nodes, 2 disjoint pairs: (0, 1) and (2, 3)
    eps = Fraction(1, 2)
    dist = apply_pair_stochastic_update(4, [(0, 1), (2, 3)], eps)

    # 1. 1-node marginals remain exactly fair (Lemma 3.1)
    for i in range(4):
        m = dist.marginal_1(i)
        assert m["0"] == Fraction(1, 2)
        assert m["1"] == Fraction(1, 2)

    # 2. Vector edge receipt on updated pair (0, 1) is eps/4 * (1, -1, -1, 1) = (1/8, -1/8, -1/8, 1/8)
    r = dist.vector_edge_receipt(0, 1)
    assert r[("0", "0")] == Fraction(1, 8)
    assert r[("0", "1")] == Fraction(-1, 8)
    assert r[("1", "0")] == Fraction(-1, 8)
    assert r[("1", "1")] == Fraction(1, 8)

    # 3. Raw l1 receipt is 1/2, TV is 1/4
    assert dist.edge_l1_receipt(0, 1) == Fraction(1, 2)
    assert dist.edge_total_variation(0, 1) == Fraction(1, 4)

    # 4. Same for pair (2, 3)
    assert dist.edge_l1_receipt(2, 3) == Fraction(1, 2)

    # 5. Non-updated pair (0, 2) has zero receipt
    assert dist.edge_l1_receipt(0, 2) == Fraction(0, 1)

    # 6. Incident tally on the 2 disjoint edges is N*eps/2 = 4*(1/2)/2 = 1 = 2 * (1/2)
    tally = compute_incident_tally(dist, [(0, 1), (2, 3)])
    assert tally == Fraction(1, 1)


def test_even_parity_counterexample():
    # Proposition 6.1
    dist = make_3bit_even_parity_distribution()

    # All 1-node marginals are fair
    for i in range(3):
        m = dist.marginal_1(i)
        assert m["0"] == Fraction(1, 2)
        assert m["1"] == Fraction(1, 2)

    # All pair marginals are uniform on {0, 1}^2
    for u, v in [(0, 1), (0, 2), (1, 2)]:
        p_uv = dist.marginal_2(u, v)
        for val in p_uv.values():
            assert val == Fraction(1, 4)
        # Vector receipts are all zero!
        assert dist.edge_l1_receipt(u, v) == Fraction(0, 1)

    # But joint state is NOT independent: p(000) = 1/4 != 1/8
    assert dist.probs["000"] == Fraction(1, 4)
    prod_000 = dist.marginal_1(0)["0"] * dist.marginal_1(1)["0"] * dist.marginal_1(2)["0"]
    assert prod_000 == Fraction(1, 8)
    assert dist.probs["000"] != prod_000


def test_invalid_parameters():
    with pytest.raises(ValueError):
        apply_pair_stochastic_update(4, [(0, 1)], Fraction(2, 1))
    with pytest.raises(ValueError):
        # Non-disjoint pairs
        apply_pair_stochastic_update(4, [(0, 1), (1, 2)], Fraction(1, 2))
