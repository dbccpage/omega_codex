# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Jeremy H. Carroll

from fractions import Fraction

import pytest

from omega_engine_majorana.engines.gaussian_covariance import (
    NotDerived,
    SingularContraction,
    admissible_2x2,
    bell_phi_plus,
    c,
    car_holds,
    contract,
    contraction_and_partial_trace,
    counts_do_not_prove_noninjective,
    covariance,
    direct_sum_r,
    eye_c,
    eye_r,
    inv_r,
    retained_blocks,
    zeros_c,
    is_antisymmetric,
    ket0,
    kron,
    majorana_ops,
    maximally_mixed_one,
    neg_r,
    omega,
    parameter_counts,
    partial_trace_last_qubit,
    pauli_x,
    pauli_y,
    pauli_z,
    permute_r,
    projector_plus,
    scale_r,
    squares_to_neg_id,
    symmetric_2x2_psd,
    zeros_r,
)


def test_one_and_two_mode_car_and_a_pair_that_fails():
    one = majorana_ops(1)
    assert one[0] == pauli_x()
    assert one[1] == pauli_y()
    assert car_holds(one)
    two = majorana_ops(2)
    ident = eye_c(2)
    assert two[0] == kron(pauli_x(), ident)
    assert two[1] == kron(pauli_y(), ident)
    assert two[2] == kron(pauli_z(), pauli_x())
    assert two[3] == kron(pauli_z(), pauli_y())
    assert majorana_ops(2, "block") == two[0::2] + two[1::2]
    assert car_holds(two)
    assert car_holds(majorana_ops(2, "block"))
    assert car_holds(majorana_ops(3))
    with pytest.raises(NotDerived) as ceiling:
        majorana_ops(4)
    assert ceiling.value.reason == "fock_dimension_ceiling_n_3"
    assert not car_holds([pauli_x(), pauli_x()])
    with pytest.raises(ValueError):
        majorana_ops(2, "site")


def test_fock_ceiling_and_bad_mode_counts_refuse():
    with pytest.raises(NotDerived) as ceiling:
        majorana_ops(4)
    assert ceiling.value.reason == "fock_dimension_ceiling_n_3"
    with pytest.raises(TypeError):
        majorana_ops(True)
    with pytest.raises(ValueError):
        majorana_ops(0)


def test_vacuum_covariance_is_minus_omega_and_two_states_share_a_different_one():
    ops = majorana_ops(1)
    vacuum = covariance(ket0(), ops)
    plus = projector_plus()
    mixed = maximally_mixed_one()
    plus_cov = covariance(plus, ops)
    mixed_cov = covariance(mixed, ops)
    assert vacuum == neg_r(omega(1))
    assert plus_cov == mixed_cov
    assert plus_cov == zeros_r(2)
    assert plus != mixed
    assert vacuum != plus_cov


def test_contraction_closed_form_singular_case_and_failed_antisymmetry():
    zero = zeros_r(2)
    ident = eye_r(2)
    beta = omega(1)
    closed = contract(zero, ident, neg_r(ident), zero, beta)
    assert closed == neg_r(beta)
    assert is_antisymmetric(closed)
    leaked = contract(zero, ident, neg_r(ident), zero, ident)
    assert leaked == neg_r(ident)
    assert not is_antisymmetric(leaked)
    skewed = contract(
        zero,
        [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(2)]],
        ident,
        [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]],
        beta,
    )
    assert skewed == [[Fraction(0), Fraction(1)], [Fraction(-2), Fraction(-2)]]
    assert skewed != neg_r(beta)
    with pytest.raises(SingularContraction):
        contract(zero, ident, ident, ident, ident)


def test_contraction_against_zero_matches_partial_trace_and_omega_does_not():
    assert partial_trace_last_qubit(bell_phi_plus()) == maximally_mixed_one()
    partial, against_omega, against_zero = contraction_and_partial_trace()
    assert (partial, against_omega, against_zero) == (zeros_r(2), omega(1), zeros_r(2))


def test_block_omega_and_interleaved_direct_sum_agree():
    assert permute_r(omega(2), [0, 2, 1, 3]) == direct_sum_r(omega(1), omega(1))


def test_two_by_two_admissibility_is_not_a_larger_psd_test():
    assert admissible_2x2(omega(1))
    assert squares_to_neg_id(omega(1))
    assert admissible_2x2(zeros_r(2))
    assert not squares_to_neg_id(zeros_r(2))
    wide = scale_r(2, omega(1))
    assert is_antisymmetric(wide)
    assert not admissible_2x2(wide)
    assert symmetric_2x2_psd(zeros_r(2))
    negative_tail = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(-1)]]
    assert not symmetric_2x2_psd(negative_tail)
    direct = direct_sum_r(zeros_r(2), scale_r(3, omega(1)))
    assert is_antisymmetric(direct)
    with pytest.raises(NotDerived) as refused_sum:
        admissible_2x2(direct)
    assert refused_sum.value.reason == "psd_check_only_for_2x2"
    with pytest.raises(NotDerived) as refused:
        symmetric_2x2_psd(zeros_r(3))
    assert refused.value.reason == "psd_check_only_for_2x2"
    with pytest.raises(ValueError):
        symmetric_2x2_psd([[1, 0], [1, 1]])


def test_parameter_counts_are_not_a_noninjectivity_proof():
    assert parameter_counts(0) == (0, 0)
    assert parameter_counts(1) == (1, 3)
    assert parameter_counts(2) == (6, 15)
    with pytest.raises(NotDerived) as refused:
        counts_do_not_prove_noninjective(1)
    assert refused.value.reason == "counts_1_3_are_not_a_noninjectivity_proof"
    with pytest.raises(TypeError):
        parameter_counts(True)


def test_shape_guards_and_integer_inverse_stay_exact():
    zero, ident = zeros_r(2), eye_r(2)
    for bad in ([[0, 0], []], [[0, 0], [0, 0, 0]], []):
        with pytest.raises(NotDerived):
            symmetric_2x2_psd(bad)
    with pytest.raises(ValueError):
        contract(zero, [[1], [1]], ident, zero, ident)
    with pytest.raises(TypeError):
        contract(zero, ident, ident, zero, [[0.5, 0], [0, 0]])
    with pytest.raises(ValueError):
        retained_blocks(zero, 0)
    with pytest.raises(ValueError):
        covariance(zeros_c(4), majorana_ops(1))
    inverse = inv_r([[2, 0], [0, 3]])
    assert inverse == [[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(1, 3)]]
    assert all(isinstance(x, Fraction) for row in inverse for x in row)


def test_parity_invariant_two_mode_covariance_collision():
    # Both states commute with parity, but they occupy different parity sectors.
    half = c(Fraction(1, 2))
    even, odd = zeros_c(4), zeros_c(4)
    even[0][0] = even[3][3] = half
    odd[1][1] = odd[2][2] = half
    assert even != odd
    ops = majorana_ops(2)
    assert covariance(even, ops) == covariance(odd, ops) == zeros_r(4)
