"""event_dispatcher.py — Domain Port for Dispatching Domain Events.

AuthorityEffect: None.
Decouples aggregate domain event emission from side-effects (e.g. logging, audit telemetry, metrics, outbox).
"""

from __future__ import annotations

from typing import Callable, Sequence, Protocol, runtime_checkable

from omega_engine_pfp.domain.events import DomainEvent


@runtime_checkable
class DomainEventDispatcherPort(Protocol):
    """Domain Event Dispatcher Port protocol.

    Clean Architecture inward interface defining domain event publication and registration contracts.
    """

    def dispatch(self, event: DomainEvent) -> None:
        """Publish a single domain event synchronously or asynchronously to registered listeners."""
        ...

    def dispatch_all(self, events: Sequence[DomainEvent]) -> None:
        """Publish a sequence of domain events atomically to registered listeners."""
        ...

    def register_handler(
        self,
        event_type: type[DomainEvent],
        handler: Callable[[DomainEvent], None],
    ) -> None:
        """Register a handler callback for a specific domain event subclass."""
        ...
