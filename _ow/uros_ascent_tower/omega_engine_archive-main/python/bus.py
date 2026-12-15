"""
Domain Event Bus Protocol.
"""
from typing import Protocol, Any

class DomainEventBus(Protocol):
    """Interface for publishing domain events."""
    
    async def publish(self, event: Any) -> None:
        """Publish an event to the bus."""
        ...
