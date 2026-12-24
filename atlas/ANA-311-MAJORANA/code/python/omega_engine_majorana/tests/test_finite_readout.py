# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Jeremy H. Carroll

from dataclasses import replace

import pytest

from omega_engine_majorana.engines.finite_readout import (
    COL0_LOOP_E8,
    SINGLE_EDGE_E8,
    ZERO_E8,
    ClearedCarrier,
    MissingReadoutTerm,
    algebraic_parity_or_refuse,
    closed_gap,
    coboundary_images,
    coordinate_split,
    d0,
    d1,
    exposure_dominated,
    kitaev_scaled3,
    left_cleared,
    length_zero,
    loops,
    m_r6_bridge_or_refuse,
    onsite_matrix,
    pfaffian,
    quarter,
    right_cleared,
    sixteenth,
    squares_to_neg_id,
    torus_closed_split,
    zero_gamma,
    zero_tau,
)


def test_sites_two_and_three_products_disagree():
    at_two_plus = algebraic_parity_or_refuse(2, 1, 1)
    at_two_minus = algebraic_parity_or_refuse(2, 1, -1)
    at_three = algebraic_parity_or_refuse(3, 4, -1)
    assert at_two_plus.onsite_product == 1
    assert at_two_plus.intersite_product == -1
    assert at_two_plus.onsite_product != at_two_plus.intersite_product
    assert at_two_minus.onsite_product == at_two_plus.onsite_product
    assert at_two_minus.intersite_product == at_two_plus.intersite_product
    assert at_three.onsite_product == 1
    assert at_three.intersite_product == -1
    assert at_three.sites == 3


def test_zero_matrix_does_not_square_to_neg_id():
    assert squares_to_neg_id(onsite_matrix(2))
    assert not squares_to_neg_id([[0, 0], [0, 0]])


def test_scaled_three_site_gap_pfaffian_is_zero():
    assert pfaffian(kitaev_scaled3(1, 1, -2, 1)) == 0


def test_scaled_onsite_product_is_64():
    assert pfaffian(kitaev_scaled3(0, 0, -2, 1)) * pfaffian(
        kitaev_scaled3(0, 0, -2, -1)
    ) == 64


def test_scaled_intersite_product_is_minus_64():
    assert pfaffian(kitaev_scaled3(1, 1, 0, 1)) * pfaffian(
        kitaev_scaled3(1, 1, 0, -1)
    ) == -64


def test_zero_and_column_loop_share_syndrome_not_loops():
    assert d1(ZERO_E8) == d1(COL0_LOOP_E8) == (0, 0, 0, 0)
    assert loops(ZERO_E8) != loops(COL0_LOOP_E8)
    edge = d0((1, 0, 0, 0))
    assert d1(edge) == d1(ZERO_E8)
    assert loops(edge) == loops(ZERO_E8)
    assert edge != COL0_LOOP_E8


def test_column_loop_is_outside_the_coboundary_image():
    images = coboundary_images()
    assert ZERO_E8 in images
    assert COL0_LOOP_E8 not in images


def test_single_edge_syndrome_is_open():
    assert d1(SINGLE_EDGE_E8) != (0, 0, 0, 0)
    assert d1(SINGLE_EDGE_E8) != d1(ZERO_E8)


def test_enumerated_closed_split_on_the_eight_edge_carrier():
    split = torus_closed_split()
    assert split.closed == 32
    assert split.coboundaries == 8
    assert split.loop_classes == 4
    assert split.weight_one_closed == 0
    assert split.light_nontrivial == 0
    assert split.min_nontrivial_weight == 2


def test_declared_pair_splits_only_on_the_second_coordinate():
    declared = coordinate_split((1, 0), (1, 1))
    other = coordinate_split((0, 1), (2, 1))
    assert declared == (0, -1)
    assert other[0] != 0
    assert other != declared


def test_missing_witness_refuses_and_names_the_absent_term():
    with pytest.raises(MissingReadoutTerm) as missing_gap:
        algebraic_parity_or_refuse(2, None, -1)
    assert missing_gap.value.missing == ("nonlocal_bulk_gap",)
    with pytest.raises(MissingReadoutTerm) as missing_twist:
        algebraic_parity_or_refuse(2, 1, None)
    assert missing_twist.value.missing == ("boundary_twist",)
    with pytest.raises(MissingReadoutTerm) as both:
        algebraic_parity_or_refuse(2, None, None)
    assert both.value.missing == ("nonlocal_bulk_gap", "boundary_twist")
    with pytest.raises(MissingReadoutTerm) as zero_gap:
        algebraic_parity_or_refuse(2, 0, 1)
    assert zero_gap.value.missing == ("nonlocal_bulk_gap",)
    with pytest.raises(MissingReadoutTerm) as bad_twist:
        algebraic_parity_or_refuse(2, 1, 0)
    assert bad_twist.value.missing == ("boundary_twist",)
    with pytest.raises(MissingReadoutTerm) as short:
        algebraic_parity_or_refuse(1, 1, -1)
    assert short.value.missing == ("sites",)


def test_float_and_bool_are_not_exact_witnesses():
    with pytest.raises(TypeError):
        algebraic_parity_or_refuse(2, 1.0, -1)
    with pytest.raises(TypeError):
        algebraic_parity_or_refuse(2, True, -1)
    with pytest.raises(TypeError):
        algebraic_parity_or_refuse(True, 1, -1)


@pytest.mark.parametrize(
    ("carrier", "left", "right", "dominated"),
    [
        (quarter(), 4, 8, True),
        (sixteenth(), 16, 8, False),
        (replace(quarter(), tau_den=8), 8, 8, True),
        (zero_gamma(), 0, 8, False),
        (zero_tau(), 0, 8, False),
        (closed_gap(), 0, 8, False),
        (length_zero(), 4, 1, False),
        (replace(quarter(), sigma_v=3), -4, 8, False),
        (replace(quarter(), sigma_v=3, length=2), 4, 4, False),
        (replace(quarter(), delta0=0, sigma_v=0, length=0), 4, 1, False),
    ],
)
def test_cleared_schedule(carrier, left, right, dominated):
    assert left_cleared(carrier) == left
    assert right_cleared(carrier) == right
    assert exposure_dominated(carrier) is dominated


def test_bool_float_and_negative_are_not_carrier_nats():
    with pytest.raises(TypeError):
        left_cleared(ClearedCarrier(True, 1, 1, 1, 1, 4, 3))
    with pytest.raises(TypeError):
        left_cleared(ClearedCarrier(1.0, 1, 1, 1, 1, 4, 3))
    with pytest.raises(ValueError, match="got -1"):
        exposure_dominated(ClearedCarrier(2, -1, 1, 1, 1, 4, 3))


def test_m_r6_slots_and_the_bridge_are_separate_refusals():
    with pytest.raises(MissingReadoutTerm) as empty:
        m_r6_bridge_or_refuse(None, None, None)
    assert empty.value.missing == (
        "device_hamiltonian_and_bath",
        "two_loop_correlator",
        "carrier_identification",
    )
    with pytest.raises(MissingReadoutTerm) as one_slot:
        m_r6_bridge_or_refuse(object(), None, object())
    assert one_slot.value.missing == ("two_loop_correlator",)
    with pytest.raises(MissingReadoutTerm) as bridgeless:
        m_r6_bridge_or_refuse(object(), object(), object())
    assert bridgeless.value.missing == ("bridge_lemma",)
    assert empty.value.missing != bridgeless.value.missing
