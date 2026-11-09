"""Unit tests for Canonical Chapters 18 through 22.

Tier 1: Local invariants, exact rational identities, and zero external I/O.
"""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.chapters import (
    QueryStatus,
    census_gaussian_integer_2x2_unitaries,
    evaluate_ch18,
    evaluate_ch19,
    evaluate_ch20,
    evaluate_ch21,
    evaluate_ch22,
    evaluate_relative_completeness,
    kochen_specker_18_vectors_uncolorable,
    povm_does_not_determine_instrument,
    pr_box_missing_global_section,
    pythagorean_phase_no_square_root,
    replay_all_canonical_chapters,
    signed_cancellation_fixture_rejected,
    signed_shear_breaks_corner,
    sorkin_3path_alternating_sum,
    verify_bridge_obligation_pricing,
    verify_classical_instrument,
    verify_stochastic_and_permutation_inverse,
)
from wdp.core import AuthorityEffect, RefusalCode


def test_ch18_quantum_reconstruction_and_classical_corner():
    """Verify stochastic permutations, Gaussian unitaries, classical instrument branch nonnegativity, and Kochen-Specker uncolorability."""
    # Identity is permutation
    id2 = ((Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 1)))
    stoch, perm = verify_stochastic_and_permutation_inverse(id2)
    assert stoch is True and perm is True

    # Census of 2x2 Gaussian unitaries over {0, +/-1, +/-i}
    census = census_gaussian_integer_2x2_unitaries()
    assert census["unitaries_found"] == 32
    assert census["all_unitaries_are_monomial"] is True

    # Signed shear
    shear = signed_shear_breaks_corner()
    assert shear["preserves_column_sums"] is True
    assert shear["exits_nonnegative_cone"] is True

    # Classical instrument branch nonnegativity and signed cancellation fixture rejection
    valid_inst = verify_classical_instrument(
        ((Fraction(1, 2), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 2))),
        ((Fraction(1, 2), Fraction(0, 1)), (Fraction(0, 1), Fraction(1, 2))),
    )
    assert valid_inst.is_ok
    cancel_inst = verify_classical_instrument(
        ((Fraction(2, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(2, 1))),
        ((Fraction(-1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(-1, 1))),
    )
    assert not cancel_inst.is_ok
    assert cancel_inst.code == RefusalCode.CERTIFICATE_MISMATCH
    cancel_report = signed_cancellation_fixture_rejected()
    assert cancel_report["sum_is_stochastic"] is True
    assert cancel_report["branch_true_has_negative_entry"] is True
    assert cancel_report["instrument_rejected"] is True

    # Kochen-Specker parity contradiction
    assert kochen_specker_18_vectors_uncolorable() is True

    res = evaluate_ch18()
    assert res.is_ok
    assert res.value["signed_cancellation_instrument_rejected"] is True
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch19_sorkin_interference_and_unpaid_interfaces():
    """Verify Sorkin I_3 vanishing for p=2 and non-vanishing for p=4, PR box contextuality, and POVM underdetermination."""
    amps = (Fraction(1, 1), Fraction(1, 1), Fraction(1, 1))
    assert sorkin_3path_alternating_sum(amps, power=2) == Fraction(0, 1)
    assert sorkin_3path_alternating_sum(amps, power=4) == Fraction(36, 1)

    # PR box
    pr = pr_box_missing_global_section()
    assert pr["chsh_value"] == Fraction(4, 1)
    assert pr["violates_classical_bound"] is True
    assert pr["has_nonnegative_global_table"] is False

    # Pythagorean phase no square root
    assert pythagorean_phase_no_square_root() is True

    # POVM underdetermines instrument
    povm = povm_does_not_determine_instrument()
    assert povm["povm_underdetermines_instrument"] is True

    res = evaluate_ch19()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch20_relative_completeness_and_5_statuses():
    """Verify 5-status partition and relative completeness."""
    assert len(QueryStatus) == 5
    queries = ("q1", "q2")
    q_map = {"q1": QueryStatus.PROVED.value, "q2": QueryStatus.REFUTED.value}
    assert evaluate_relative_completeness(q_map, queries) is True

    # Out of partition status fails
    bad_map = {"q1": "SOME_UNKNOWN_STATUS", "q2": QueryStatus.REFUTED.value}
    assert evaluate_relative_completeness(bad_map, queries) is False

    res = evaluate_ch20()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch21_bridge_obligations_and_pricing():
    """Verify bridge obligation pricing and admissions accounting."""
    admissions = {"adm1": "provider1", "adm2": "provider2"}
    pricing = verify_bridge_obligation_pricing(admissions)
    assert pricing["all_admissions_priced"] is True
    assert pricing["admissions_count"] == 2

    # Circular/self-referential admission fails
    bad_adm = {"adm1": "adm1"}
    bad_pricing = verify_bridge_obligation_pricing(bad_adm)
    assert bad_pricing["all_admissions_priced"] is False

    res = evaluate_ch21()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch22_synthesis_and_master_replay():
    """Verify complete end-to-end replay of Chapters 1 through 21 and synthesis closure."""
    replay_res = replay_all_canonical_chapters()
    assert replay_res.is_ok
    assert len(replay_res.value) == 21

    res = evaluate_ch22()
    assert res.is_ok
    assert res.value["master_synthesis_replayed_chapters"] == 21
    assert res.value["tripartite_closure_verified"] is True
    assert res.authority_effect == AuthorityEffect.NONE


def test_genuine_gaussian_unitary_census_structure():
    """Assert census evaluates exactly 625 candidates and identifies the 32 monomial unitaries."""
    census = census_gaussian_integer_2x2_unitaries()
    assert census["total_matrices_evaluated"] == 625
    assert census["unitaries_found"] == 32
    assert census["all_unitaries_are_monomial"] is True
    assert census["phase_blind_readout_is_permutation"] is True


def test_pythagorean_phase_positive_control():
    """Positive control: z = (-7 + 24i)/25 HAS a rational square root, while (3 + 4i)/5 DOES NOT."""
    # (3 + 4i)/5 has u^2 = 4/5, not square in Q
    assert pythagorean_phase_no_square_root() is True

    # z = (-7 + 24i)/25 has square root (3 + 4i)/5 in Q(i)
    # u^2 = (1 + (-7/25))/2 = 9/25 = (3/5)^2; v^2 = (1 - (-7/25))/2 = 16/25 = (4/5)^2
    from wdp.chapters.ch19_unpaid_interfaces import _has_rational_square_root
    assert _has_rational_square_root(Fraction(9, 25)) is True
    assert _has_rational_square_root(Fraction(16, 25)) is True


def test_pr_box_missing_global_section_positive_control():
    """Positive control: A classical local deterministic box admits a global section, while PR box is infeasible."""
    pr = pr_box_missing_global_section()
    assert pr["chsh_value"] == Fraction(4, 1)
    assert pr["violates_classical_bound"] is True
    assert pr["has_nonnegative_global_table"] is False
    assert pr["contextuality_witnessed"] is True

    # Verify positive control: classical box with p(0, 0 | x, y) = 1 is FEASIBLE under solve_standard_lp
    from itertools import product
    from wdp.obstruction import solve_standard_lp
    profiles = list(product((0, 1), repeat=4))
    n_vars = len(profiles)
    costs = [Fraction(0, 1)] * n_vars
    rows = [[Fraction(1, 1)] * n_vars]
    rhs = [Fraction(1, 1)]
    for x in (0, 1):
        for y in (0, 1):
            for a in (0, 1):
                for b in (0, 1):
                    row = [Fraction(0, 1)] * n_vars
                    for idx, (a0, a1, b0, b1) in enumerate(profiles):
                        ax = a0 if x == 0 else a1
                        by = b0 if y == 0 else b1
                        if ax == a and by == b:
                            row[idx] = Fraction(1, 1)
                    rows.append(row)
                    rhs.append(Fraction(1, 1) if (a == 0 and b == 0) else Fraction(0, 1))

    local_lp = solve_standard_lp(costs, rows, rhs)
    assert local_lp.is_ok is True

