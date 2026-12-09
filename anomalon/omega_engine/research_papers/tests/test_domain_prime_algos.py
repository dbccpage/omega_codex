"""Tests for Algorithm Prime Triad and GENESIS Primitives."""

import pytest

from anomalon.omega_engine.research_papers.domain.prime_algos.anti_cheat_laws import (
    AntiCheatHaltingLaws,
    AntiCheatViolation,
)
from anomalon.omega_engine.research_papers.domain.prime_algos.genesis_primitives import (
    PrimitiveDifference,
)
from anomalon.omega_engine.research_papers.domain.prime_algos.prime_triad import (
    AdmittedPacket,
    MasterContinuationPredicate,
    PrimeDeclarationOrder,
)


def test_prime_000_declaration_order() -> None:
    order = PrimeDeclarationOrder(
        source_locus_hash="locus_01",
        candidate_carrier="carrier_C0",
        observer_probe="probe_J",
        primitive_difference="diff_omega",
        zero_rel="delta_0",
        witness_or_refusal="witness_chi",
        quotient_lift_policy="policy_quotient",
    )
    assert order.is_complete()

    packet = AdmittedPacket(
        packet_id="PKT_001",
        declaration=order,
        carrier_degree=0,
        authority_effect="None",
    )
    assert packet.scoped_status == "LOCAL_GREEN_FOR_SCOPE"


def test_master_continuation_predicate() -> None:
    pred = MasterContinuationPredicate(
        outstanding_obligation=True,
        higher_obligation_witness=True,
        next_carrier_declared=True,
        adapter_sound=True,
        detector_adequate=True,
        minimal_licensed_lift=True,
        skeleton_preserved=True,
        budget_available=True,
        gtla_refusal=False,
    )
    assert pred.can_continue()

    # If GTLA refusal is True -> cannot continue
    blocked = MasterContinuationPredicate(
        outstanding_obligation=True,
        higher_obligation_witness=True,
        next_carrier_declared=True,
        adapter_sound=True,
        detector_adequate=True,
        minimal_licensed_lift=True,
        skeleton_preserved=True,
        budget_available=True,
        gtla_refusal=True,
    )
    assert not blocked.can_continue()


def test_anti_cheat_law_1_no_degree_laundering() -> None:
    with pytest.raises(AntiCheatViolation, match="No Degree Laundering"):
        AntiCheatHaltingLaws.check_law_1_no_degree_laundering(
            current_degree=1,
            target_degree=2,
            has_higher_obligation=False,
        )


def test_genesis_strict_irreflexivity() -> None:
    # Identical elements must violate strict irreflexivity
    with pytest.raises(ValueError, match="Strict Irreflexivity Violation"):
        PrimitiveDifference(
            source="point_A",
            target="point_A",
            carrier_id="carrier_0",
            difference_witness="witness_0",
        )
