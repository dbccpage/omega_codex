"""Decision defenses evaluated by the native engine. AuthorityEffect: None.

The adapter behind :class:`IDecisionDefender`. It encodes a decision and an evidence basis
in the wire form of ``omega_contracts::council_decision_wire``, sends it to the runtime
action ``council_decision_defend`` (or ``council_standard_decision`` for the pivotal seats)
and decodes the answer into the domain records. It computes no outcome, redundancy,
citation check or staleness force itself; those are Rust's.

Two checks stay here because they bind Python inputs, not the rule: the basis digest that
ties a stored record to its decision, basis and policy (``STALE_BASIS_MISMATCH``), and the
transport refusals of the host seam, raised as ``DECISION_DEFENDER_UNAVAILABLE`` with the
seam's code as detail. No fallback evaluates the rule in Python.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from omega_engine_governance.domain.council_deliberation.decision import CouncilDecision
from omega_engine_governance.domain.council_deliberation.decision_defenses import (
    DefendedRecord,
    DefensePolicy,
    DefenseReason,
    EvidenceBasis,
    StalenessVerdict,
    basis_digest,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_operations.domain.rop.result import Err

DEFEND_ACTION = "council_decision_defend"
DECIDE_ACTION = "council_standard_decision"


def _seats(decision: CouncilDecision) -> list[dict]:
    return [seat.to_payload() for seat in decision.context.seats]


def _ballots(decision: CouncilDecision) -> list[dict]:
    return [
        {"seat_id": ballot.seat_id, "choice": ballot.choice.value}
        for ballot in sorted(decision.ballots, key=lambda ballot: ballot.seat_id)
    ]


def _reasons(rows: list) -> tuple[DefenseReason, ...]:
    return tuple(DefenseReason(code, detail) for code, detail in rows)


def _record(wire: Mapping[str, Any], digest) -> DefendedRecord:
    return DefendedRecord(
        vote_outcome=wire["vote_outcome"],
        status=wire["status"],
        reasons=_reasons(wire["reasons"]),
        citations=tuple((seat_id, tuple(items)) for seat_id, items in wire["citations"]),
        pivotal_seats=tuple(wire["pivotal_seats"]),
        min_redundancy=wire["min_redundancy"],
        required_redundancy=wire["required_redundancy"],
        target_checked=wire["target_checked"],
        basis_digest=digest,
    )


def _unwrap(answer: Mapping[str, Any]) -> Mapping[str, Any]:
    """The ``ok`` value, or the rule's refusal raised by name."""
    if "ok" in answer:
        return answer["ok"]
    error = answer["error"]
    raise DomainInvariantError(error["code"], error.get("detail", ""))


class RustDecisionDefender:
    """``IDecisionDefender`` over the native host; one subprocess per call."""

    def __init__(self, host: RustSymbolGameHost | None = None) -> None:
        self._host = host or RustSymbolGameHost()

    def _call(self, action: str, payload: dict) -> Mapping[str, Any]:
        outcome = self._host.invoke_runtime(action, payload)
        if isinstance(outcome, Err):
            raise DomainInvariantError("DECISION_DEFENDER_UNAVAILABLE", outcome.error.code)
        native = outcome.value
        if native.get("success") is not True or not isinstance(native.get("result"), dict):
            raise DomainInvariantError(
                "DECISION_DEFENDER_UNAVAILABLE", str(native.get("error") or "no result")
            )
        return native["result"]

    def _payload(self, decision: CouncilDecision, basis: EvidenceBasis, policy: DefensePolicy) -> dict:
        if type(decision) is not CouncilDecision or type(basis) is not EvidenceBasis:
            raise DomainInvariantError("INVALID_DEFENSE_INPUT")
        if type(policy) is not DefensePolicy:
            raise DomainInvariantError("INVALID_DEFENSE_INPUT")
        return {
            "seats": _seats(decision),
            "ballots": _ballots(decision),
            "k": policy.k,
            "prior": basis.to_payload(),
        }

    def defend(
        self, decision: CouncilDecision, basis: EvidenceBasis, policy: DefensePolicy
    ) -> DefendedRecord:
        answer = self._call(DEFEND_ACTION, self._payload(decision, basis, policy))
        return _record(_unwrap(answer["defend"]), basis_digest(decision, basis, policy))

    def reassess(
        self, decision: CouncilDecision, policy: DefensePolicy, prior: EvidenceBasis,
        current: EvidenceBasis, record: DefendedRecord,
        current_decision: CouncilDecision | None = None,
    ) -> StalenessVerdict:
        if type(record) is not DefendedRecord or record.basis_digest != basis_digest(
            decision, prior, policy
        ):
            raise DomainInvariantError("STALE_BASIS_MISMATCH")
        if type(current) is not EvidenceBasis:
            raise DomainInvariantError("INVALID_DEFENSE_INPUT")
        later = decision if current_decision is None else current_decision
        if type(later) is not CouncilDecision:
            raise DomainInvariantError("INVALID_DEFENSE_INPUT")
        payload = self._payload(decision, prior, policy)
        payload["current"] = current.to_payload()
        if current_decision is not None:
            payload["current_ballots"] = _ballots(later)
        answer = self._call(DEFEND_ACTION, payload)
        _unwrap(answer["defend"])
        verdict = _unwrap(answer["reassess"])
        rechecked = verdict["record"]
        return StalenessVerdict(
            status=verdict["status"],
            forces=tuple(verdict["forces"]),
            triggers=tuple(verdict["triggers"]),
            rechecked=verdict["rechecked"],
            reasons=_reasons(verdict["reasons"]),
            record=None if rechecked is None else _record(
                rechecked, basis_digest(later, current, policy)
            ),
        )

    def pivotal_seats(self, decision: CouncilDecision) -> tuple[str, ...]:
        """Ids of the seats whose single-position change alters the outcome, sorted by id."""
        if type(decision) is not CouncilDecision:
            raise DomainInvariantError("INVALID_DEFENSE_INPUT")
        answer = self._call(DECIDE_ACTION, {
            "policy_id": decision.context.policy_id,
            "seats": _seats(decision),
            "ballots": _ballots(decision),
        })
        return tuple(_unwrap(answer)["pivotal_seats"])
