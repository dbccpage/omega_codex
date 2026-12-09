"""Tests for Calculus of Obstruction, Descent, and Authority (CODA)."""

from fractions import Fraction

import pytest

from anomalon.omega_engine.research_papers.domain.coda.dual_witness import ExactDualWitnessValidator
from anomalon.omega_engine.research_papers.domain.coda.gtla_authority import (
    GTLAAuthorityResolver,
    GTLATerminalOutcome,
)
from anomalon.omega_engine.research_papers.domain.coda.halt_guards import SevenHaltGuards
from anomalon.omega_engine.research_papers.domain.coda.layers import CODALayer


def test_coda_nine_layer_stack_nomenclature() -> None:
    assert len(CODALayer) == 9
    assert CODALayer.FOC == 1
    assert CODALayer.Q == 5
    assert CODALayer.Q.canonical_name == "The Continuum"
    assert CODALayer.GTLA == 9

    # Rejection of obsolete misnomer
    with pytest.raises(ValueError, match="forbidden"):
        CODALayer.from_str("Quantum Enclosure")


def test_exact_dual_witness_optimal() -> None:
    primal = (Fraction(1, 2), Fraction(1, 2))
    dual = (Fraction(1, 1), Fraction(0, 1))
    cost = Fraction(1, 1)
    val = Fraction(1, 1)

    cert = ExactDualWitnessValidator.verify(primal, dual, cost, val)
    assert cert.is_optimal
    assert cert.duality_gap == Fraction(0, 1)
    assert cert.authority_effect == "None"


def test_seven_halt_guards_role_split() -> None:
    # Proposer == Authorizer must fail Guard 7
    res = SevenHaltGuards.evaluate(
        carrier_id="c1",
        evidence_cochain_size=1,
        has_dual_witness=True,
        loss_ledger_audited=True,
        has_licensed_lift=True,
        remaining_budget=Fraction(5, 1),
        proposer_id="agent_alice",
        authorizer_id="agent_alice",  # Violation
    )
    assert not res.all_passed
    assert not res.guard_7_role_split
    assert any("Guard 7 Failed" in r for r in res.refusal_reasons)


def test_gtla_authority_firewall() -> None:
    # Zero defects without external key -> REFUSED
    result = GTLAAuthorityResolver.resolve(
        all_guards_passed=True,
        has_stable_residual=False,
        anomalon_id=None,
        external_cryptographic_grant=None,
    )
    assert result.outcome == GTLATerminalOutcome.REFUSED

    # With external key -> AUTHORIZED
    authorized_res = GTLAAuthorityResolver.resolve(
        all_guards_passed=True,
        has_stable_residual=False,
        anomalon_id=None,
        external_cryptographic_grant="CRYPTOGRAPHIC_KEY_777",
    )
    assert authorized_res.outcome == GTLATerminalOutcome.AUTHORIZED
    assert authorized_res.grant_key == "CRYPTOGRAPHIC_KEY_777"
