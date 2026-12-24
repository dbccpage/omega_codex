"""
--- yaml
title: sprint_events
file_name: sprint_events.py
file_location: ~/anomalon/anomalon_kernel/memory/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

import logging
import threading
from dataclasses import dataclass, field
from datetime import datetime, timezone
from enum import Enum
from typing import Protocol, runtime_checkable

logger = logging.getLogger(__name__)


class EventType(Enum):
    PHASE_START = "phase_start"
    PHASE_COMPLETE = "phase_complete"
    GATE_PASSED = "gate_passed"
    GATE_FAILED = "gate_failed"
    STORY_DONE = "story_done"


def _utc_now() -> datetime:
    return datetime.now(timezone.utc)


@dataclass(frozen=True)
class SprintEvent:
    event_type: EventType
    sprint_id: str
    phase: str
    step_name: str = ""
    timestamp: datetime = field(default_factory=_utc_now)
    metadata: dict[str, object] = field(default_factory=dict)

    @classmethod
    def create(
        cls,
        event_type: EventType,
        sprint_id: str,
        phase: str,
        step_name: str = "",
        **metadata: object,
    ) -> SprintEvent:
        return cls(
            event_type=event_type,
            sprint_id=sprint_id,
            phase=phase,
            step_name=step_name,
            timestamp=_utc_now(),
            metadata=dict(metadata),
        )


@runtime_checkable
class EventStoreProtocol(Protocol):
    def append(self, event: SprintEvent) -> None: ...
    def query(self, sprint_id: str, event_type: EventType | None = None) -> list[SprintEvent]: ...


class InMemoryEventStore:
    def __init__(self) -> None:
        self._events: list[SprintEvent] = []
        self._lock: threading.Lock = threading.Lock()

    def append(self, event: SprintEvent) -> None:
        with self._lock:
            self._events.append(event)
            logger.debug("Event recorded: %s sprint=%s", event.event_type.value, event.sprint_id)

    def query(self, sprint_id: str, event_type: EventType | None = None) -> list[SprintEvent]:
        with self._lock:
            return [
                e for e in self._events
                if e.sprint_id == sprint_id and (event_type is None or e.event_type == event_type)
            ]


def calculate_velocity(store: EventStoreProtocol, sprint_id: str) -> dict[str, int]:
    all_events = store.query(sprint_id)
    return {
        "stories_completed": len(store.query(sprint_id, EventType.STORY_DONE)),
        "phases_completed": len(store.query(sprint_id, EventType.PHASE_COMPLETE)),
        "total_events": len(all_events),
    }


def calculate_blocker_summary(store: EventStoreProtocol, sprint_id: str) -> dict[str, object]:
    gate_failed = store.query(sprint_id, EventType.GATE_FAILED)
    gate_passed = store.query(sprint_id, EventType.GATE_PASSED)
    total = len(gate_failed) + len(gate_passed)
    return {
        "total_failures": len(gate_failed),
        "failed_gates": [e.step_name for e in gate_failed],
        "failure_rate": len(gate_failed) / total if total > 0 else 0.0,
    }
