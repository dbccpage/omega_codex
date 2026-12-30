"""Exact controls for the tied-multiplier square.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product

import pytest

import tied_multiplier_square as m

QUARTERS = [Fraction(k, 4) for k in range(4)]
HALF = Fraction(1, 2)


@pytest.mark.parametrize("alpha,beta", list(product(QUARTERS, repeat=2)))
def test_cycle_condition_agrees_with_an_independent_search(alpha, beta):
    phases = m.edge_phases(alpha, beta)
    assert m.local_checks_pass(alpha, beta)
    for ties in (m.INDEPENDENT, m.TIED_INTO_TARGETS):
        assert m.cycle_condition(phases, ties)[1] == (m.search(phases, ties, 4) is not None)
    assert m.cycle_condition(phases, m.INDEPENDENT) == (False, True)
    assert m.cycle_condition(phases, m.TIED_INTO_TARGETS) == (True, alpha == beta)


def test_finer_phases():
    for a, b in product(range(6), repeat=2):
        phases = m.edge_phases(Fraction(a, 6), Fraction(b, 6))
        assert m.cycle_condition(phases, m.TIED_INTO_TARGETS)[1] == (m.search(phases, m.TIED_INTO_TARGETS, 6) is not None)


def test_tables_see_the_relative_phase_but_not_a_common_one():
    base = m.target_list(Fraction(0), Fraction(0))
    turned = tuple(m.multiply((0, 1), z) for z in base)
    assert m.interference_table(base) == m.interference_table(turned)
    assert m.interference_table(base) != m.interference_table(m.target_list(Fraction(0), HALF))


def test_a_conjugated_sublist_is_not_an_even_edge():
    assert m.edge_parity(((1, 0), (0, 1))) == "same"
    assert m.edge_parity(((1, 0), (0, -1))) == "conjugate"
    assert m.edge_parity(((1, 0), (1, 0))) == "neither"


def test_ties_along_the_other_pairing_do_not_constrain():
    """Tying v1's edges only: the cycle has entries +1 and -1 there, others stay free."""
    phases = m.edge_phases(Fraction(0), HALF)
    assert m.cycle_condition(phases, ((0, 2), (1,), (3,))) == (False, True)
    assert m.search(phases, ((0, 2), (1,), (3,)), 4) is not None


def test_restriction_map_check_cannot_see_the_tie():
    """Path A accepts both squares: the poset has no chain with a middle element."""
    for beta in (Fraction(0), HALF):
        system = m.declared_restrictions(m.edge_phases(Fraction(0), beta))
        assert m.longest_chain(system) == 2
    assert m.cycle_condition(m.edge_phases(Fraction(0), HALF), m.TIED_INTO_TARGETS) == (True, False)


def test_bad_partition_is_refused():
    with pytest.raises(ValueError):
        m.cycle_condition(m.edge_phases(Fraction(0), HALF), ((0, 1), (2,)))
