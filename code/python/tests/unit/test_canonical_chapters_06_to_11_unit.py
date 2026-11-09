"""Unit tests for Canonical Chapters 06 through 11.

Tier 1: Local invariants, exact rational identities, and zero external I/O.
"""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.chapters import (
    critical_context_witnesses,
    cycle_patch_max_cost,
    duration_sum,
    evaluate_ch06,
    evaluate_ch07,
    evaluate_ch08,
    evaluate_ch09,
    evaluate_ch10,
    evaluate_ch11,
    grammar_resolution_bound,
    is_reachability_strict_partial_order,
    normalize_finite_weights,
    normalize_lp,
    observer_family_order,
    pushforward_measure,
    quotient_observer_bound,
    tarjan_scc_condensation,
    verify_lp_norms_distinct,
)
from wdp.core import AuthorityEffect


def test_ch06_succession_and_constitutive_order():
    """Verify strict partial order reachability on DAGs and Tarjan SCC condensation."""
    # Linear chain DAG
    v_dag = (0, 1, 2)
    e_dag = ((0, 1), (1, 2))
    tr, irrefl = is_reachability_strict_partial_order(v_dag, e_dag)
    assert tr is True
    assert irrefl is True

    # Cycle graph
    v_cyc = (0, 1)
    e_cyc = ((0, 1), (1, 0))
    _, irrefl_cyc = is_reachability_strict_partial_order(v_cyc, e_cyc)
    assert irrefl_cyc is False

    sccs = tarjan_scc_condensation(v_cyc, e_cyc)
    assert len(sccs) == 1
    assert set(sccs[0]) == {0, 1}

    res = evaluate_ch06()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch07_duration_additivity_and_clocks():
    """Verify exact path duration additivity and potential independence."""
    durations = (Fraction(1, 3), Fraction(2, 3), Fraction(4, 3))
    assert duration_sum(durations) == Fraction(7, 3)

    # Empty durations should give 0
    assert duration_sum(()) == Fraction(0, 1)

    # Negative duration must raise
    with pytest.raises(ValueError):
        duration_sum((Fraction(-1, 2),))

    res = evaluate_ch07()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch08_multiplicity_and_finite_measures():
    """Verify weight normalization and pushforward measure preservation."""
    masses = (Fraction(3, 1), Fraction(7, 1))
    probs = normalize_finite_weights(masses)
    assert probs == (Fraction(3, 10), Fraction(7, 10))
    assert sum(probs) == Fraction(1, 1)

    # Pushforward check
    atom_dict = {"a": Fraction(1, 4), "b": Fraction(3, 4)}
    mapping = {"a": "target_1", "b": "target_1"}
    nu = pushforward_measure(atom_dict, mapping)
    assert nu["target_1"] == Fraction(1, 1)

    res = evaluate_ch08()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch09_probability_fences_and_lp_norms():
    """Verify distinctness of L1 and L2^2 probability normalizations on amplitudes."""
    amps = (Fraction(1, 1), Fraction(2, 1))
    p1 = normalize_lp(amps, 1)
    p2 = normalize_lp(amps, 2)
    assert p1 == (Fraction(1, 3), Fraction(2, 3))
    assert p2 == (Fraction(1, 5), Fraction(4, 5))
    assert verify_lp_norms_distinct(amps, 1, 2) is True

    res = evaluate_ch09()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch10_layered_observer_and_grammar_resolution():
    """Verify grammar resolution pigeonhole limit and observer kernel order."""
    classes = ("c1", "c2", "c3")
    rep_map = {"c1": "word1", "c2": "word1", "c3": "word2"}
    vocab = ("word1", "word2")
    bound_info = grammar_resolution_bound(classes, rep_map, vocab)
    assert bound_info["respects_bound"] is True
    assert bound_info["pigeonhole_collision_detected"] is True

    # Kernel order
    observers = {
        "identity": ((Fraction(1, 1),),),
        "zero": ((Fraction(0, 1),),),
    }
    pairs = observer_family_order(observers)
    assert ("identity", "zero") in pairs

    assert quotient_observer_bound(Fraction(5, 2)) == Fraction(5, 2)

    res = evaluate_ch10()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch11_intersubjective_descent_and_cycle_defects():
    """Verify cycle patch maximum defect and critical context detection."""
    # (m - 1)/m * |c|
    assert cycle_patch_max_cost(3, Fraction(1, 1)) == Fraction(2, 3)
    assert cycle_patch_max_cost(5, Fraction(10, 1)) == Fraction(4, 5) * 10 == Fraction(8, 1)

    # Critical context detection
    states = (0, 1)
    contexts = ("C_base", "C_split")
    profile = {
        ("C_base", 0): "same",
        ("C_base", 1): "same",
        ("C_split", 0): "val0",
        ("C_split", 1): "val1",
    }
    witnesses = critical_context_witnesses(states, contexts, profile)
    assert (0, 1, "C_split") in witnesses

    res = evaluate_ch11()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE
