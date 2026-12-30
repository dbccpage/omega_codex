"""Exact checks on the finite refinement instance of Section 7.4."""
import sys
from fractions import Fraction as Q
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import refinement_extension as m


@pytest.mark.parametrize("record,pattern", [("C", m.ALIGNED), ("D", m.OPPOSED)])
def test_each_refinement_forgets_to_the_root_and_obeys_chsh(record, pattern):
    tables, root = m.refined_tables(record, pattern), m.root_tables()
    for pair in m.PAIRS:
        full = tables[(*pair, record)]
        assert sum(full.values()) == 1 and min(full.values()) >= 0
        assert m.marginal(full, (0, 1)) == root[pair]
    for sign in m.SIGNS:
        given = {pair: {(a, b): 2 * w for (a, b, s), w in tables[(*pair, record)].items() if s == sign}
                 for pair in m.PAIRS}
        assert max(m.chsh_scores(given)) <= 2
    assert set(m.chsh_scores(root)) == {0}


def test_conflicting_refinements_are_separately_but_not_jointly_feasible():
    result = {k: v[0] for k, v in m.instance(m.OPPOSED).items()}
    assert result == {"root": "FEASIBLE", "C": "FEASIBLE", "D": "FEASIBLE", "joint": "INFEASIBLE"}


def test_control_has_an_explicit_coherent_family():
    result = m.instance(m.ALIGNED)
    assert {v[0] for v in result.values()} == {"FEASIBLE"}
    measure = result["joint"][1]
    assert sum(measure.values()) == 1
    for record, position in (("C", 4), ("D", 5)):
        for pair in m.PAIRS:
            index = [m.ROOT.index(v) for v in pair] + [position]
            expected = {k: w for k, w in m.refined_tables(record, m.ALIGNED)[(*pair, record)].items() if w}
            assert m.marginal(measure, index) == expected


def test_hand_certificate_separates_without_the_solver():
    smallest, value = m.hand_certificate()
    assert smallest >= 0 and value < 0


def test_a_single_refinement_never_obstructs():
    """Averaging any refined measure over its record already yields a root measure."""
    status, measure = m.decide((*m.ROOT, "D"), m.refined_tables("D", m.OPPOSED))
    assert status == "FEASIBLE"
    for pair in m.PAIRS:
        index = [m.ROOT.index(v) for v in pair]
        assert m.marginal(measure, index) == m.root_tables()[pair]


def test_tampered_table_is_caught():
    broken = m.refined_tables("C", m.ALIGNED)
    key = next(iter(broken))
    broken[key][(1, 1, 1)] += Q(1, 8)
    assert m.decide((*m.ROOT, "C"), broken)[0] == "INFEASIBLE"
