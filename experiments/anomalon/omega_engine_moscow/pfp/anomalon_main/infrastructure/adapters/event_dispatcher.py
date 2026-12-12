"""event_dispatcher.py — In-Memory Domain Event Dispatcher Adapter.

AuthorityEffect: None.
Implementation of DomainEventDispatcherPort for in-process event broadcast and audit capture.
"""

from __future__ import annotations

from collections import defaultdict
from typing import Callable, Sequence

from omega_engine_pfp.domain.events import DomainEvent
from omega_engine_pfp.domain.ports.event_dispatcher import DomainEventDispatcherPort


class InMemoryEventDispatcher(DomainEventDispatcherPort):
    """In-memory domain event dispatcher and telemetry recorder.

    AuthorityEffect: None.
    Stores all dispatched domain events in an append-only in-memory journal and invokes
    registered handlers synchronously in registration order.
    """

    def __init__(self) -> None:
        self._handlers: dict[type[DomainEvent], list[Callable[[DomainEvent], None]]] = defaultdict(list)
        self._dispatched: list[DomainEvent] = []

    @property
    def dispatched_events(self) -> tuple[DomainEvent, ...]:
        """Return an immutable snapshot of all dispatched domain events."""
        return tuple(self._dispatched)

    def dispatch(self, event: DomainEvent) -> None:
        """Record and broadcast a single domain event."""
        if not isinstance(event, DomainEvent):
            raise TypeError(f"Expected DomainEvent, got {type(event).__name__}")
        self._dispatched.append(event)

        # Notify direct type listeners
        for handler in self._handlers.get(type(event), []):
            handler(event)

        # Also notify base DomainEvent listeners if different
        if type(event) is not DomainEvent:
            for handler in self._handlers.get(DomainEvent, []):
                handler(event)

    def dispatch_all(self, events: Sequence[DomainEvent]) -> None:
        """Record and broadcast a sequence of domain events."""
        for event in events:
            self.dispatch(event)

    def register_handler(
        self,
        event_type: type[DomainEvent],
        handler: Callable[[DomainEvent], None],
    ) -> None:
        """Register a handler callback for an event type."""
        if not (isinstance(event_type, type) and issubclass(event_type, DomainEvent)):
            raise TypeError("event_type must be a subclass of DomainEvent")
        if not callable(handler):
            raise TypeError("handler must be callable")
        self._handlers[event_type].append(handler)

    def clear(self) -> None:
        """Clear dispatched event history for test hermeticity."""
        self._dispatched.clear()
