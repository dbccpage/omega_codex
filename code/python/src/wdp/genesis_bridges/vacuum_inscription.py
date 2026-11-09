"""Genesis vacuum, initial mark, inertia theorems, and deterministic append-fold replay.

AuthorityEffect: None; exact constructive genesis mechanics.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Sequence

from ..core import Accepted, Outcome, RefusalCode, Refused


@dataclass(frozen=True)
class VacuumState:
    """The initial vacuum configuration Omega on null carrier."""
    mark: str = "<>"
    carrier_size: int = 0
    admitted_events: tuple[dict[str, Any], ...] = ()


@dataclass(frozen=True)
class ReplayState:
    """State resulting from deterministic append-fold replay."""
    final_mark: str
    event_count: int
    history_digest: str


class ProposalAdmissionGuard:
    """Evaluates proposals against declared admission rules with typed refusal."""

    def __init__(self, allowed_rules: Sequence[str] | None = None) -> None:
        self.allowed_rules = set(allowed_rules or ["RULE_INSCRIBE", "RULE_EXTEND", "RULE_REPAIR"])

    def evaluate_proposal(self, proposal: dict[str, Any]) -> Outcome[dict[str, Any]]:
        rule = proposal.get("rule")
        if not rule or rule not in self.allowed_rules:
            return Refused(RefusalCode.NO_RULE, f"Proposal rule '{rule}' is not admitted")
        return Accepted(proposal)


def deterministic_replay(events: Sequence[dict[str, Any]]) -> Outcome[ReplayState]:
    """Execute append-fold law: replay(H1 o H2) = replay(H2, replay(H1, Omega))."""
    if not isinstance(events, (list, tuple)):
        return Refused(RefusalCode.INVALID_INPUT, "Events must be a sequence")

    current_mark = "<>"
    for idx, ev in enumerate(events):
        if not isinstance(ev, dict):
            return Refused(RefusalCode.INVALID_INPUT, f"Event at index {idx} must be a dict")
        op = ev.get("op", "IDLE")
        if op == "INSCRIBE":
            current_mark = f"{current_mark}:{ev.get('val', idx)}"
        elif op == "REFUSE":
            return Refused(RefusalCode.NO_RULE, f"Refusal encountered during replay at step {idx}")

    import hashlib
    digest = hashlib.sha256(current_mark.encode("utf-8")).hexdigest()

    return Accepted(ReplayState(
        final_mark=current_mark,
        event_count=len(events),
        history_digest=digest,
    ))
