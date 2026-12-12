"""In-memory event ledger. AuthorityEffect: None."""

from __future__ import annotations

from omega_engine_cognitive_operations.domain.events import DomainEvent
from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result


class MemoryLedger:
    def __init__(self) -> None:
        self.events: list[DomainEvent] = []

    def append(self, events: tuple[DomainEvent, ...]) -> Result[None, Refusal]:
        if not events:
            return Ok(None)
        bout_id = events[0].bout_id
        existing = [e for e in self.events if e.bout_id == bout_id]
        if existing:
            if tuple(existing) != events:
                return Err(
                    Refusal(
                        RefusalCode.LEDGER_CONFLICT,
                        f"divergent events for bout {bout_id}",
                    )
                )
            return Ok(None)
        self.events.extend(events)
        return Ok(None)

    def events_for(self, bout_id: str) -> tuple[DomainEvent, ...]:
        return tuple(event for event in self.events if event.bout_id == bout_id)
