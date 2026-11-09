"""Adversarial mutations targeting boundary conditions, negative weights, and symmetry."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp import (
    FiniteComplex,
    RefusalCode,
    Refused,
    check_nilpotence_d1_d0,
    check_nilpotence_d2_d1,
    d0_matrix,
    d1_matrix,
    exact_quotient_l1,
    rp2_torsion_witness,
    verify_failed_sameness_properties,
)


def test_negative_edge_weight_refused(triangle_complex):
    cochain = (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1))
    # Negative weight injected on second edge
    negative_weights = (Fraction(1, 1), Fraction(-1, 1), Fraction(1, 1))

    res = exact_quotient_l1(triangle_complex, cochain, negative_weights)
    assert not res.is_ok
    assert isinstance(res, Refused)
    assert res.code == RefusalCode.INVALID_INPUT
    assert "strictly positive" in res.message


def test_zero_edge_weight_refused(triangle_complex):
    cochain = (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1))
    zero_weights = (Fraction(1, 1), Fraction(0, 1), Fraction(1, 1))

    res = exact_quotient_l1(triangle_complex, cochain, zero_weights)
    assert not res.is_ok
    assert isinstance(res, Refused)
    assert res.code == RefusalCode.INVALID_INPUT


def test_asymmetric_sameness_relation_detected():
    # Construct an explicitly asymmetric predicate
    carrier = (0, 1, 2)

    def asym_pred(x: object, y: object) -> bool:
        if (x, y) == (0, 1):
            return False
        if (x, y) == (1, 0):
            return True
        return x == y

    # When evaluated on (0, 1), failed sameness properties detect asymmetry
    props = verify_failed_sameness_properties(asym_pred, 0, 1, carrier)
    assert props["failed_predicate"] is True
    assert props["symmetric_no_order"] is False


def test_perturbed_boundary_breaks_nilpotence(triangle_complex):
    # Verify standard nilpotence d1 o d0 = 0
    assert check_nilpotence_d1_d0(triangle_complex)

    d0 = d0_matrix(triangle_complex)
    d1 = d1_matrix(triangle_complex)

    # Mutate d1 entry to simulate corrupted orientation or sign flip
    corrupted_d1 = list(list(row) for row in d1)
    corrupted_d1[0][0] = -corrupted_d1[0][0]  # flip sign

    # Compute composite (corrupted_d1 * d0)
    composite = []
    for r in corrupted_d1:
        row_res = []
        for c in range(len(d0[0])):
            entry = sum(r[k] * d0[k][c] for k in range(len(d0)))
            row_res.append(entry)
        composite.append(row_res)

    # Composite is no longer identically zero
    is_zero = all(entry == Fraction(0, 1) for row in composite for entry in row)
    assert not is_zero


def test_rp2_torsion_integer_repair_rejection():
    # RP^2 has 2-torsion obstruction: rational repair cost is 1/2, integer repair floor is 1
    witness = rp2_torsion_witness()
    assert witness["has_2torsion_gap"] is True
    assert witness["rational_repair_cost"] == Fraction(1, 2)
    assert witness["integral_repair_floor"] == Fraction(1, 1)
    assert witness["is_rationally_exact"] is False

    # A claim that integer repair cost == 1/2 is strictly false
    claimed_integer_cost = Fraction(1, 2)
    assert claimed_integer_cost < witness["integral_repair_floor"]
