"""
--- yaml
title: pg_event_store
file_name: pg_event_store.py
file_location: ~/anomalon/anomalon_kernel/memory/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

import json
import logging
from datetime import timezone
from typing import Any

from sqlalchemy import text
from sqlalchemy.orm import Session

from anomalon_kernel.infrastructure.persistence.sprint_events import EventType, SprintEvent

logger = logging.getLogger(__name__)


class PgEventStore:
    """PostgreSQL implementation of EventStoreProtocol. Target table: agents.sprint_events."""

    def __init__(self, session: Session) -> None:
        self._session = session

    def append(self, event: SprintEvent) -> None:
        metadata_json = json.dumps(event.metadata) if event.metadata else "{}"
        self._session.execute(
            text(
                "INSERT INTO agents.sprint_events "
                "(event_type, sprint_id, phase, step_name, timestamp, metadata) "
                "VALUES (:event_type, :sprint_id, :phase, :step_name, :timestamp, :metadata::jsonb)"
            ),
            {
                "event_type": event.event_type.value
                if isinstance(event.event_type, EventType)
                else str(event.event_type),
                "sprint_id": event.sprint_id,
                "phase": event.phase,
                "step_name": event.step_name,
                "timestamp": event.timestamp,
                "metadata": metadata_json,
            },
        )
        self._session.commit()

    def query(
        self,
        sprint_id: str,
        event_type: EventType | None = None,
    ) -> list[SprintEvent]:
        if event_type is not None:
            et_val = event_type.value if isinstance(event_type, EventType) else str(event_type)
            result = self._session.execute(
                text(
                    "SELECT event_type, sprint_id, phase, step_name, timestamp, metadata "
                    "FROM agents.sprint_events "
                    "WHERE sprint_id = :sprint_id AND event_type = :event_type "
                    "ORDER BY timestamp"
                ),
                {"sprint_id": sprint_id, "event_type": et_val},
            )
        else:
            result = self._session.execute(
                text(
                    "SELECT event_type, sprint_id, phase, step_name, timestamp, metadata "
                    "FROM agents.sprint_events WHERE sprint_id = :sprint_id ORDER BY timestamp"
                ),
                {"sprint_id": sprint_id},
            )
        events: list[SprintEvent] = []
        for row in result:
            meta: dict[str, Any] = {}
            if row.metadata:
                meta = row.metadata if isinstance(row.metadata, dict) else json.loads(row.metadata)
            ts = row.timestamp
            if ts and not ts.tzinfo:
                ts = ts.replace(tzinfo=timezone.utc)
            events.append(
                SprintEvent(
                    event_type=EventType(row.event_type),
                    sprint_id=row.sprint_id,
                    phase=row.phase,
                    step_name=row.step_name,
                    timestamp=ts,
                    metadata=meta,
                )
            )
        return events
