"""Versioned persistence for configured decisions; no invented legacy context. AuthorityEffect: None."""

from __future__ import annotations

import json
from fractions import Fraction

from omega_engine_governance.domain.council_deliberation.council_jurisdiction import (
    CouncilJurisdiction,
)
from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilDecision,
    CouncilSeat,
    DecisionContext,
    SeatRole,
    SignedBallot,
    canonical_bytes,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.swarm_control.council_vote_choice import CouncilVoteChoice


def encode_decision(decision: CouncilDecision | None) -> str | None:
    if decision is None:
        return None
    return canonical_bytes(
        {
            "schema": decision.context.decision_schema,
            "authority_effect": "None",
            "context": decision.context.to_payload(),
            "context_digest": decision.context.digest.value,
            "ballots": [ballot.to_payload() for ballot in decision.ballots],
        }
    ).decode()


def _seat(payload: dict) -> CouncilSeat:
    numerator, denominator = payload["weight"]
    if type(numerator) is not int or type(denominator) is not int or denominator <= 0:
        raise DomainInvariantError("INVALID_STORED_WEIGHT")
    return CouncilSeat(
        payload["seat_id"],
        Fraction(numerator, denominator),
        SeatRole(payload["role"]),
        payload["recused"],
    )


def _unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate stored decision key")
        result[key] = value
    return result


def decode_decision(raw: str | None, session_id: str, council_id: str) -> CouncilDecision | None:
    if raw is None:
        return None
    try:
        payload = json.loads(raw, object_pairs_hook=_unique_object)
        context_fields = dict(payload["context"])
        context_fields["seats"] = tuple(_seat(seat) for seat in context_fields["seats"])
        for name in ("motion_digest", "evidence_digest", "contract_digest"):
            context_fields[name] = Digest.sha256(context_fields[name])
        if "jurisdiction" in context_fields:
            context_fields["jurisdiction"] = CouncilJurisdiction.from_payload(context_fields["jurisdiction"])
        if "appeal_binding" in context_fields:
            context_fields["appeal_binding"] = Digest.sha256(context_fields["appeal_binding"])
        context = DecisionContext(**context_fields)
        ballots = tuple(
            SignedBallot(
                session_id=ballot["session_id"],
                context_digest=Digest.sha256(ballot["context_digest"]),
                principal_id=ballot["principal_id"],
                seat_id=ballot["seat_id"],
                grant_id=ballot["grant_id"],
                choice=CouncilVoteChoice(ballot["choice"]),
                signature=ballot["signature"],
            )
            for ballot in payload["ballots"]
        )
        decision = CouncilDecision(context, ballots)
        if context.council_id != council_id or any(b.session_id != session_id for b in ballots):
            raise DomainInvariantError("STORED_DECISION_SCOPE_MISMATCH")
        if canonical_bytes(payload).decode() != encode_decision(decision):
            raise DomainInvariantError("STORED_DECISION_BINDING_MISMATCH")
        return decision
    except (ValueError, TypeError, KeyError, AttributeError) as exc:
        raise DomainInvariantError("INVALID_STORED_DECISION", str(exc)) from exc
