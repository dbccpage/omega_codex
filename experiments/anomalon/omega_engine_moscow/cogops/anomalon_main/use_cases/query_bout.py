"""Read a bout back from the ledger. AuthorityEffect: None."""

from __future__ import annotations

from omega_engine_cognitive_operations.domain.events import DomainEvent
from omega_engine_cognitive_operations.domain.ports import EventLedger
from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result


def get_bout(ledger: EventLedger, bout_id: str) -> Result[tuple[DomainEvent, ...], Refusal]:
    token = bout_id.removeprefix("sha256:") if type(bout_id) is str else ""
    if not token or "/" in token or "\\" in token or "\0" in token or ".." in token:
        return Err(Refusal(RefusalCode.OUTSIDE_CONTAINMENT, "bout id is not a plain ledger key"))
    try:
        return Ok(ledger.events_for(bout_id))
    except (ValueError, OSError) as exc:
        return Err(Refusal(RefusalCode.UNREADABLE_SUBJECT, f"ledger read failed: {exc}"))
