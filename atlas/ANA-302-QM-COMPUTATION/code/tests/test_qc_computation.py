# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Jeremy H. Carroll

from fractions import Fraction

import pytest

from omega_engine_majorana.engines.finite_readout import (
    exposure_dominated,
    quarter,
    sixteenth,
)
from qc_computation import (
    _HADAMARD_K,
    _born,
    H2Account,
    NotDerived,
    barrier_status,
    certificate_holds,
    computational_zero_weights,
    counting_bound_suffices,
    cooling_margin,
    d2_burst,
    d2_idle,
    d31_idle,
    decoder_margin,
    device_failure_changes_factoring,
    enumeration_matches_counting_bound,
    evaluate_nodes,
    even_weight,
    factoring_in_p,
    hadamard_integer_on_zero,
    h2_sufficient_stop,
    mub6_status,
    named_accounts_for_distance,
    one_verdict,
    phase_precision_ceiling,
    quantum_query_lower_bound,
    regime_row,
    repair_slots,
    some_strategy_works,
    unordered_pairs,
)


def _by_id():
    return {(row.node_id, row.statement_id): row for row in evaluate_nodes()}


def test_node_statuses_are_computed_and_not_one_verdict():
    rows = _by_id()
    assert rows[("QC-H1-01", "L2_pfaffian_products")].detail == (2, 1, -1)
    assert rows[("QC-H1-01", "L2_pfaffian_products")].computed_status == "EXACT_FINITE_CHECK"
    torus = rows[("QC-H1-02", "eight_edge_enumeration")]
    assert torus.detail == (32, 8, 4, 2)
    assert torus.computed_status == "EXACT_FINITE_CHECK"
    empty = rows[("QC-H1-03", "three_slots_absent")]
    bridge = rows[("QC-H1-03", "placeholders_still_lack_a_bridge")]
    assert empty.detail == (
        "device_hamiltonian_and_bath",
        "two_loop_correlator",
        "carrier_identification",
    )
    assert bridge.detail == ("bridge_lemma",)
    assert empty.computed_status == "OPEN"
    assert bridge.computed_status == "OPEN"
    gate = rows[("QC-H1-GATE", "no_laboratory_record")]
    assert exposure_dominated(quarter()) is True
    assert exposure_dominated(sixteenth()) is False
    assert gate.detail == (True, False)
    assert gate.computed_status == "OPEN"
    margins = rows[("QC-H2-02", "declared_account_margins")]
    assert margins.detail[0] == decoder_margin(d2_burst()) == -8
    assert margins.detail[1] == decoder_margin(d2_idle()) == 0
    assert margins.computed_status == "EXACT_FINITE_CHECK"
    assert rows[("QC-H2-03", "cool_short_margin")].detail == (-19, 1500)
    assert rows[("QC-H2-03", "cool_short_margin")].computed_status == "EXACT_FINITE_CHECK"
    assert rows[("QC-H2-03", "phase_precision_ceiling")].detail == (
        "no_phase_resolution_in_this_module",
    )
    assert rows[("QC-H2-03", "phase_precision_ceiling")].computed_status == "NOT_DERIVED"
    assert rows[("QC-H2-01", "unordered_terminal_pairs")].detail == (6, 3, 0)
    assert rows[("QC-H2-01", "unordered_terminal_pairs")].computed_status == "EXACT_FINITE_CHECK"
    assert rows[("QC-H2-GATE", "distance_15_absent")].computed_status == "OPEN"
    for name in ("relativization", "natural_proofs", "algebrization"):
        assert rows[("QC-H3A-01", name)].detail == (name,)
        assert rows[("QC-H3A-01", name)].computed_status == "NOT_DERIVED"
    query = rows[("QC-H3B-02", "unique_mark_classical_queries_n4")]
    matches = tuple(enumeration_matches_counting_bound(n) for n in range(1, 7))
    assert query.detail == (
        matches,
        counting_bound_suffices(4, 2),
        counting_bound_suffices(4, 3),
    )
    assert query.computed_status == "EXACT_FINITE_CHECK"
    factor = rows[("QC-H3B-02", "no_polynomial_factor_record")]
    assert factor.detail == (factoring_in_p(None),)
    assert factor.computed_status == "OPEN"
    assert rows[("QC-H3A-GATE", "three_bit_plant")].computed_status == "FINITE_PLANT_ONLY"
    assert rows[("QC-H3B-02", "quantum_query_lower_bound")].computed_status == "NOT_DERIVED"
    assert rows[("QC-ROOT-01", "mub6")].computed_status == "NOT_DERIVED"
    assert rows[("QC-SYNTH-01", "three_open_cells")].detail == ("OPEN", "OPEN", "OPEN")
    statuses = {row.computed_status for row in rows.values()}
    assert "P_EQUALS_NP" not in statuses
    assert "P_NEQ_NP" not in statuses
    assert statuses != {"OPEN"}


def test_burst_and_idle_share_cooling_and_not_the_stop():
    assert d2_burst().p_cool == d2_idle().p_cool
    assert d2_burst().n == d2_idle().n
    assert d2_burst().depth == d2_idle().depth
    assert d2_burst().lambda_burst != d2_idle().lambda_burst
    assert cooling_margin(d2_burst()) == cooling_margin(d2_idle())
    assert h2_sufficient_stop(d2_burst()) is True
    assert h2_sufficient_stop(d2_idle()) is False


def test_distance_15_is_not_an_account_and_31_is_two_accounts():
    with pytest.raises(NotDerived) as missing:
        named_accounts_for_distance(15)
    assert missing.value.reason == "d_15_is_not_an_account"
    pair = named_accounts_for_distance(31)
    assert len(pair) == 2
    assert {account.d for account in pair} == {31}
    assert h2_sufficient_stop(pair[0]) != h2_sufficient_stop(pair[1])
    with pytest.raises(NotDerived) as absent:
        named_accounts_for_distance(0)
    assert absent.value.reason == "no_named_account_for_0"
    assert repair_slots(d31_idle()) == 15
    with pytest.raises(TypeError):
        named_accounts_for_distance(True)
    with pytest.raises(ValueError):
        named_accounts_for_distance(-1)


def test_zero_distance_slots_are_zero_and_bad_nats_refuse():
    zero = H2Account(0, 0, 0, 0, 0, 0)
    assert repair_slots(zero) == 0
    assert h2_sufficient_stop(zero) is False
    with pytest.raises(TypeError):
        H2Account(True, 0, 0, 0, 0, 0)
    with pytest.raises(ValueError):
        H2Account(1, -1, 0, 0, 0, 0)


def test_query_bound_matches_enumeration_only_through_six():
    for domain in range(1, 7):
        assert enumeration_matches_counting_bound(domain)
    assert some_strategy_works(4, 2) is False
    assert some_strategy_works(4, 3) is True
    assert counting_bound_suffices(4, 2) is False
    assert counting_bound_suffices(1, 0) is True
    with pytest.raises(NotDerived) as ceiling:
        enumeration_matches_counting_bound(7)
    assert ceiling.value.reason == "enumeration_ceiling_n_6"
    with pytest.raises(NotDerived) as strategy_ceiling:
        some_strategy_works(7, 0)
    assert strategy_ceiling.value.reason == "enumeration_ceiling_n_6"
    with pytest.raises(ValueError):
        counting_bound_suffices(0, 0)
    with pytest.raises(TypeError):
        counting_bound_suffices(True, 1)


def test_hadamard_weights_are_not_the_computational_basis_weights():
    gate = ((1, 1), (1, -1))
    pauli_x = ((0, 1), (1, 0))
    pauli_z = ((1, 0), (0, -1))

    def product(left, right):
        return tuple(
            tuple(sum(left[i][t] * right[t][j] for t in range(2)) for j in range(2))
            for i in range(2)
        )

    image = tuple(sum(gate[i][j] * (1, 0)[j] for j in range(2)) for i in range(2))
    norm = image[0] * image[0] + image[1] * image[1]
    assert hadamard_integer_on_zero() == (
        Fraction(image[0] * image[0], norm),
        Fraction(image[1] * image[1], norm),
    )
    assert computational_zero_weights() == (Fraction(1), Fraction(0))
    gram = product(tuple(zip(*gate)), gate)
    conjugated = product(product(gate, pauli_x), gate)
    two_z = tuple(tuple(2 * entry for entry in row) for row in pauli_z)
    assert gram == ((2, 0), (0, 2))
    assert conjugated == two_z
    row = _by_id()[("QC-H3B-02", "one_hadamard_on_zero")]
    assert row.detail == (hadamard_integer_on_zero(), computational_zero_weights(), gram, conjugated)
    assert row.computed_status == "EXACT_FINITE_CHECK"


def test_certificate_plant_splits_weight_from_parity_and_from_even_weight():
    assert certificate_holds(1, True, True, False, False) is True
    assert certificate_holds(1, True, False, False, False) is False
    assert certificate_holds(1, False, True, False, False) is False
    assert certificate_holds(1, False, True, True, False) is False
    assert even_weight(False, False) is True
    assert even_weight(True, True) is True
    assert even_weight(True, False) is False
    assert unordered_pairs(4) == 6
    assert unordered_pairs(3) == 3
    assert unordered_pairs(1) == 0
    with pytest.raises(TypeError):
        certificate_holds(True, True, True, False, False)
    with pytest.raises(TypeError):
        unordered_pairs(True)


def test_refusals_are_reached():
    with pytest.raises(NotDerived) as absent:
        mub6_status(None)
    assert absent.value.reason == "no_mub_derivation"
    with pytest.raises(NotDerived) as proposed:
        mub6_status(3)
    assert proposed.value.reason == "proposed_value_is_not_a_derivation"
    for name in ("relativization", "natural_proofs", "algebrization"):
        with pytest.raises(NotDerived) as open_barrier:
            barrier_status(name, None)
        assert open_barrier.value.reason == name
        with pytest.raises(NotDerived) as supplied:
            barrier_status(name, {"proved": True})
        assert supplied.value.reason == f"{name}_caller_object_not_checked"
    with pytest.raises(ValueError):
        barrier_status("P_EQUALS_NP", None)
    assert factoring_in_p(None) is False
    for flag in (True, False):
        assert device_failure_changes_factoring(flag, None) is False
        with pytest.raises(NotDerived) as record:
            device_failure_changes_factoring(flag, {"factors": (2, 3)})
        assert record.value.reason == "record_not_checked"
    with pytest.raises(ValueError):
        quantum_query_lower_bound(0)
    with pytest.raises(NotDerived) as quantum:
        quantum_query_lower_bound(4)
    assert quantum.value.reason == "quantum_query_lower_bound_not_derived"
    with pytest.raises(NotDerived) as phase:
        phase_precision_ceiling(None)
    assert phase.value.reason == "no_phase_resolution_in_this_module"
    with pytest.raises(NotDerived) as phase_record:
        phase_precision_ceiling({"delta_phi": 1})
    assert phase_record.value.reason == "phase_record_not_checked"
    with pytest.raises(NotDerived) as collapsed:
        one_verdict(("OPEN", "OPEN", "OPEN"))
    assert "OPEN,OPEN,OPEN" in collapsed.value.reason
    with pytest.raises(NotDerived) as supplied_regime:
        regime_row((None, None, "supplied"))
    assert supplied_regime.value.reason == "str"
    assert regime_row((None, None, None)) == ("OPEN", "OPEN", "OPEN")


def test_equal_basis_reports_can_diverge_after_the_same_gate():
    """The TFQM continuation test needs the relative sign discarded at readout."""
    plus, minus = (1, 1), (1, -1)
    assert _born(plus) == _born(minus) == (Fraction(1, 2), Fraction(1, 2))

    def after_gate(vector):
        return _born(tuple(a * vector[0] + b * vector[1] for a, b in _HADAMARD_K))

    assert after_gate(plus) == (1, 0)
    assert after_gate(minus) == (0, 1)
