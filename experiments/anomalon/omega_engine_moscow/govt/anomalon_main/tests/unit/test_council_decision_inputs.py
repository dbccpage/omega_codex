"""Strict frozen policy inputs; these are configured proposals, not deployment ratification."""

from dataclasses import FrozenInstanceError, replace
from fractions import Fraction

import pytest

from omega_engine_governance.domain.council_deliberation.decision import (
    STANDARD_POLICY,
    CouncilSeat,
    DecisionContext,
    SeatRole,
    SignedBallot,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)


def context():
    return DecisionContext(
        "council",
        "roster-1",
        (CouncilSeat("A", Fraction(1)),),
        "motion",
        1,
        Digest("1" * 64),
        Digest("2" * 64),
        Digest("3" * 64),
        STANDARD_POLICY,
    )


@pytest.mark.parametrize("weight", [True, 1, 0.5, "1/2", Fraction(0), Fraction(-1)])
def test_nonpositive_or_inexact_voting_weights_refused(weight):
    with pytest.raises(DomainInvariantError):
        CouncilSeat("A", weight)


@pytest.mark.parametrize("role", [SeatRole.OBSERVER, SeatRole.BLACKROD])
def test_nonvoting_roles_cannot_be_assigned_weight(role):
    with pytest.raises(DomainInvariantError, match="INVALID_SEAT_WEIGHT"):
        CouncilSeat("watcher", Fraction(1), role)


@pytest.mark.parametrize("choice", [True, False, 1, "AYE", "YES", "unknown"])
def test_vote_choices_are_exact_enum_values(choice):
    with pytest.raises(DomainInvariantError, match="INVALID_VOTE_CHOICE"):
        SignedBallot("session", context().digest, "principal", "A", "grant", choice, "0" * 64)


@pytest.mark.parametrize(
    "changes",
    [
        {"motion_revision": True},
        {"motion_revision": 0},
        {"policy_id": "structural"},
        {"policy_id": "emergency"},
        {"seats": []},
        {"seats": ()},
        {"seats": (CouncilSeat("A", Fraction(1)), CouncilSeat("A", Fraction(2)))},
    ],
)
def test_malformed_or_unsupported_context_refused(changes):
    with pytest.raises(DomainInvariantError):
        replace(context(), **changes)


@pytest.mark.parametrize(
    "changes",
    [
        {"council_id": "other"},
        {"roster_revision": "roster-2"},
        {"seats": (CouncilSeat("A", Fraction(3, 2)),)},
        {"seats": (CouncilSeat("A", Fraction(1), recused=True),)},
        {"motion_id": "other-motion"},
        {"motion_revision": 2},
        {"motion_digest": Digest("4" * 64)},
        {"evidence_digest": Digest("5" * 64)},
        {"contract_digest": Digest("6" * 64)},
    ],
)
def test_context_digest_binds_every_configured_input(changes):
    original = context()
    assert replace(original, **changes).digest != original.digest


def test_context_is_immutable_and_roster_order_is_canonical():
    first = CouncilSeat("A", Fraction(2, 3))
    second = CouncilSeat("B", Fraction(1, 3))
    forward = replace(context(), seats=(first, second))
    reverse = replace(context(), seats=(second, first))
    assert forward == reverse
    assert forward.digest == reverse.digest
    assert forward.electorate_weight == 1
    with pytest.raises(FrozenInstanceError):
        forward.motion_revision = 2
