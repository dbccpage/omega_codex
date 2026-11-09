"""Integration tests replaying exact Lean 4 theorem bindings across Canonical Chapters 1-22."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.chapters.ch01_admitted_cut import closed_form_pointed_census, enumerate_pointed_relations
from wdp.chapters.ch03_symmetry_retention import verify_no_equivariant_selection
from wdp.chapters.ch04_cochains_quotients import solve_triangle_circulation_certificate
from wdp.chapters.ch07_duration_clocks import (
    check_exact_path_independence,
    duration_sum,
)
from wdp.cochains import FiniteComplex
from wdp.chapters.ch10_layered_observer import (
    grammar_resolution_bound,
    observer_family_order,
)
from wdp.chapters.ch14_self_reference import presentation_blind_spot
from wdp.chapters.ch16_spatial_curvature import function_descends_obstruction
from wdp.chapters.ch18_quantum_audit import (
    census_gaussian_integer_2x2_unitaries,
    kochen_specker_18_vectors_uncolorable,
    signed_shear_breaks_corner,
    verify_stochastic_and_permutation_inverse,
)
from wdp.chapters.ch19_unpaid_interfaces import povm_does_not_determine_instrument


def test_wdp_ch01_p02_pointed_relation_independence():
    """WDP-CH01-P02 <-> Lean: pointed_relation_independence_fin."""
    c1 = closed_form_pointed_census(1)
    assert c1.total == 2
    assert c1.related == 1

    c2 = closed_form_pointed_census(2)
    assert c2.total == 64
    assert c2.related == 32
    assert c2.distinct == 32

    c3 = closed_form_pointed_census(3)
    assert c3.total == 4608


def test_wdp_ch03_p01_no_fully_invariant_point():
    """WDP-CH03-P01 <-> Lean: no_fully_invariant_point."""
    assert verify_no_equivariant_selection(2) is True
    assert verify_no_equivariant_selection(3) is True
    assert verify_no_equivariant_selection(4) is True


def test_wdp_ch04_p07_and_p08_dual_certificate_and_filled_triangle():
    """WDP-CH04-P07/P08 <-> Lean: dual_certificate_lower_bound, filled_triangle_signature."""
    res = solve_triangle_circulation_certificate()
    assert res.phi1 == Fraction(2, 1)
    assert res.gamma2 == Fraction(2, 1)
    assert res.d1_norm == Fraction(1, 1)
    assert res.r_cl == Fraction(1, 1)
    # Dual circulation witness pairing: y = (1, 1, -1), delta = (1, 1, 0)
    # <y, delta> = 1*1 + 1*1 + (-1)*0 = 2 == phi1
    y = res.dual_circulation
    delta = (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1))
    dual_pairing = sum(y[i] * delta[i] for i in range(3))
    assert dual_pairing == res.phi1


def test_wdp_ch07_p01_and_p02_duration_append_and_exact_independence():
    """WDP-CH07-P01/P02 <-> Lean: duration_append, exact_duration_path_independent."""
    d1 = (Fraction(1, 3), Fraction(2, 5))
    d2 = (Fraction(3, 7), Fraction(1, 2))
    assert duration_sum(d1 + d2) == duration_sum(d1) + duration_sum(d2)

    potential = {0: Fraction(0, 1), 1: Fraction(5, 3), 2: Fraction(9, 2), 3: Fraction(9, 2)}
    path1 = (0, 1, 2)
    path2 = (0, 2)
    assert check_exact_path_independence(potential, path1, path2) is True


def test_wdp_ch10_p02_and_p03_observer_order_and_grammar_resolution():
    """WDP-CH10-P02/P03 <-> Lean: declared_family_order, grammar_resolution_bound."""
    id_obs = ((Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 1)))
    proj_obs = ((Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(0, 1)))
    zero_obs = ((Fraction(0, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(0, 1)))

    observers = {"identity": id_obs, "proj": proj_obs, "zero": zero_obs}
    order = observer_family_order(observers)
    # identity <= proj, identity <= zero, proj <= zero
    assert ("identity", "proj") in order
    assert ("identity", "zero") in order
    assert ("proj", "zero") in order

    classes = ("c1", "c2", "c3")
    report_map = {"c1": "g1", "c2": "g1", "c3": "g2"}
    grammar = ("g1", "g2")
    bound = grammar_resolution_bound(classes, report_map, grammar)
    assert bound["pigeonhole_collision_detected"] is True
    assert bound["visible_reports_count"] <= len(grammar)


def test_wdp_ch14_p01_presentation_blind_spot():
    """WDP-CH14-P01 <-> Lean: presentation_blind_spot."""
    q_map = {"x1": "q0", "x2": "q0", "x3": "q1"}
    f_map = {"q0": 42, "q1": 99}
    assert presentation_blind_spot(q_map, f_map, "x1", "x2") is True


def test_wdp_ch16_p01_function_descends_iff_fiber_constant():
    """WDP-CH16-P01 <-> Lean: function_descends_iff_fiber_constant."""
    states = (0, 1, 2, 3)
    presentations = ("p0", "p1")
    q = {0: "p0", 1: "p0", 2: "p1", 3: "p1"}

    # Fiber-constant target descends
    target_ok = {0: 10, 1: 10, 2: 20, 3: 20}
    descends, obstr = function_descends_obstruction(states, presentations, q, target_ok)
    assert descends is True
    assert len(obstr) == 0

    # Non-fiber-constant target fails to descend
    target_bad = {0: 10, 1: 11, 2: 20, 3: 20}
    descends_bad, obstr_bad = function_descends_obstruction(states, presentations, q, target_bad)
    assert descends_bad is False
    assert len(obstr_bad) > 0


def test_wdp_ch18_p02_p04_p05_p07_reconstruction_theorems():
    """WDP-CH18 Lean theorems: nonnegative weights, unitary package, classical corner ends, mixtures."""
    # P02: Stochastic matrix with stochastic inverse is permutation
    perm_mat = ((Fraction(0, 1), Fraction(1, 1)), (Fraction(1, 1), Fraction(0, 1)))
    is_stoch, is_perm = verify_stochastic_and_permutation_inverse(perm_mat)
    assert is_stoch is True
    assert is_perm is True

    # P04: Gaussian integer 2x2 unitaries are all monomial
    unitaries_data = census_gaussian_integer_2x2_unitaries()
    assert unitaries_data["unitaries_found"] == 32
    assert unitaries_data["all_unitaries_are_monomial"] is True
    assert unitaries_data["phase_blind_readout_is_permutation"] is True

    # P05: Signed shear breaks the non-negative cone while preserving column sums
    shear_data = signed_shear_breaks_corner()
    assert shear_data["preserves_column_sums"] is True
    assert shear_data["exits_nonnegative_cone"] is True

    # P07 / KS: Parity contradiction on non-contextual coloring
    assert kochen_specker_18_vectors_uncolorable() is True


def test_wdp_ch19_p14_povm_does_not_determine_instrument():
    """WDP-CH19-P14 <-> Lean: povm_does_not_determine_the_instrument."""
    inst_data = povm_does_not_determine_instrument()
    assert inst_data["povm_underdetermines_instrument"] is True
    assert inst_data["states_are_parallel"] is False
