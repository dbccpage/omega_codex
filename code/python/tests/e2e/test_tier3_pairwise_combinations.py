"""E2E Tier 3: Pairwise cross-cutting domain combinations."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp import (
    born_affine_readout,
    check_nilpotence_d2_d1,
    compute_obstruction_signature,
    edge_sign_gauge_transport,
    meron_plaquette_syndrome_recovery,
    pythagorean_phase_unit,
    pythagorean_power_mod5,
    sharp_observer_completion_dim,
)


def test_obstruction_times_gauge_transport(triangle_complex):
    # Base cochain
    delta = (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1))
    sig_orig = compute_obstruction_signature(triangle_complex, delta).value

    # Apply sign gauge transformation D_sigma
    sigma = (1, 1, 1)
    delta_t, _ = edge_sign_gauge_transport(triangle_complex, delta, sigma)
    sig_trans = compute_obstruction_signature(triangle_complex, delta_t).value

    # Norms and classes must be preserved identically
    assert sig_orig.phi1 == sig_trans.phi1
    assert sig_orig.gamma2 == sig_trans.gamma2
    assert sig_orig.diagnostic_class == sig_trans.diagnostic_class


def test_born_rule_times_pythagorean_phase():
    # Compute Born readout with phase matrix constructed from Pythagorean unit
    u = pythagorean_phase_unit()
    # State |u><u| on single mode
    rho = ((u.norm_sq(), Fraction(0, 1)), (Fraction(0, 1), Fraction(0, 1)))
    # Effect is projection
    e = ((Fraction(1, 1), Fraction(0, 1)), (Fraction(0, 1), Fraction(0, 1)))

    p_half = born_affine_readout(rho, e, Fraction(1, 2))
    assert p_half == Fraction(3, 4)

    # Powers of u modulo 5 remain invariant
    re, im = pythagorean_power_mod5(10)
    assert (re, im) == (3, 4)


def test_swap_times_observer_completion():
    # 2D swap state representation and observer completion
    R = [[Fraction(1, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(1, 1)]]
    B1 = [[Fraction(1, 1), Fraction(1, 1)]]
    O0 = [[Fraction(1, 1), Fraction(0, 1)]]

    report = sharp_observer_completion_dim(R, B1, O0)
    assert report.dim_r_inter_b1 == 1
    assert report.dim_r_inter_b1_inter_ker_o0 == 0
    assert report.completion_dim == 1


def test_nilpotence_times_meron_syndromes(tetrahedron_complex):
    # Simplicial nilpotence on 3-cells
    assert check_nilpotence_d2_d1(tetrahedron_complex) is True
    # Meron single bond syndrome recovery
    bond = meron_plaquette_syndrome_recovery((0, 1, 1, 0))
    assert bond == (1,)


def test_canonical_chapters_pairwise_combinations():
    """Verify cross-domain pairwise interactions across canonical chapter mechanics."""
    from wdp.chapters.ch04_cochains_quotients import solve_triangle_circulation_certificate
    from wdp.chapters.ch07_duration_clocks import duration_sum
    from wdp.chapters.ch16_spatial_curvature import normalized_chain_contraction_check
    from wdp.chapters.ch17_weighted_histories import history_matrix_power_sum
    from wdp.chapters.ch18_quantum_audit import census_gaussian_integer_2x2_unitaries
    from wdp.chapters.ch19_unpaid_interfaces import sorkin_3path_alternating_sum

    # Pair 1: Ch 4 Certificate x Ch 16 Chain Contraction
    cert_res = solve_triangle_circulation_certificate()
    assert cert_res.phi1 == Fraction(2, 1)
    # 2D to 1D chain contraction retraction check
    inclusion = ((Fraction(1, 1),), (Fraction(0, 1),))
    retraction = ((Fraction(1, 1), Fraction(0, 1)),)
    assert normalized_chain_contraction_check(inclusion, retraction) is True

    # Pair 2: Ch 7 Duration x Ch 17 History Matrix
    d_step = duration_sum((Fraction(1, 4), Fraction(1, 4)))
    t_mat = ((d_step, Fraction(1, 2)), (Fraction(1, 2), d_step))
    p_step = history_matrix_power_sum(t_mat, 0, 0, 1)
    assert p_step == d_step

    # Pair 3: Ch 18 Classical Corner x Ch 19 Sorkin Readout
    census = census_gaussian_integer_2x2_unitaries()
    assert census["unitaries_found"] == 32
    i3_zero = sorkin_3path_alternating_sum((Fraction(1, 1), Fraction(1, 1), Fraction(1, 1)), power=2)
    assert i3_zero == Fraction(0, 1)
