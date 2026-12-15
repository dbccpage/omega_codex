"""
--- yaml
title: status_machine
file_name: status_machine.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/service_components/service_base/status_machine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Status machine for pipeline engines.

Validates state transitions and provides status constants.
"""

from dataclasses import dataclass
from enum import Enum


class Status(str, Enum):
    """Standard pipeline statuses."""

    PENDING = "pending"
    PROCESSING = "processing"
    DONE = "done"
    ERROR = "error"

    # Scraper-specific
    SCRAPING = "scraping"
    SCRAPED = "scraped"


@dataclass(frozen=True)
class StatusTransition:
    """A valid status transition."""

    from_status: str
    to_status: str


class StatusMachine:
    """
    Validates status transitions for pipeline jobs.

    Default transitions:
    - pending → processing → done
    - pending → processing → error
    - error → pending (requeue)
    """

    # Default valid transitions
    DEFAULT_TRANSITIONS: set[StatusTransition] = {
        StatusTransition("pending", "processing"),
        StatusTransition("processing", "done"),
        StatusTransition("processing", "error"),
        StatusTransition("error", "pending"),  # Requeue
    }

    # Scraper-specific transitions
    SCRAPER_TRANSITIONS: set[StatusTransition] = {
        StatusTransition("pending", "scraping"),
        StatusTransition("scraping", "scraped"),
        StatusTransition("scraping", "error"),
        StatusTransition("error", "pending"),
    }

    def __init__(
        self,
        valid_transitions: set[StatusTransition] | None = None,
    ):
        """
        Initialize status machine with valid transitions.

        Args:
            valid_transitions: Set of valid transitions. Uses DEFAULT_TRANSITIONS if None.
        """
        self.transitions = valid_transitions or self.DEFAULT_TRANSITIONS

    def is_valid_transition(self, from_status: str, to_status: str) -> bool:
        """
        Check if a transition is valid.

        Args:
            from_status: Current status
            to_status: Target status

        Returns:
            True if transition is allowed
        """
        return StatusTransition(from_status, to_status) in self.transitions

    def validate_transition(self, from_status: str, to_status: str) -> None:
        """
        Validate a transition, raising ValueError if invalid.

        Args:
            from_status: Current status
            to_status: Target status

        Raises:
            ValueError: If transition is not allowed
        """
        if not self.is_valid_transition(from_status, to_status):
            raise ValueError(
                f"Invalid status transition: {from_status} → {to_status}. "
                f"Valid transitions: {self.get_valid_next_statuses(from_status)}"
            )

    def get_valid_next_statuses(self, current_status: str) -> list[str]:
        """
        Get list of valid next statuses from current status.

        Args:
            current_status: Current status

        Returns:
            List of valid target statuses
        """
        return [t.to_status for t in self.transitions if t.from_status == current_status]

    def is_terminal(self, status: str) -> bool:
        """
        Check if a status is terminal (no valid transitions out).

        Args:
            status: Status to check

        Returns:
            True if no transitions from this status
        """
        return len(self.get_valid_next_statuses(status)) == 0

    def is_error(self, status: str) -> bool:
        """Check if status indicates an error state."""
        return status in (Status.ERROR.value, "error")

    def is_pending(self, status: str) -> bool:
        """Check if status indicates a pending state."""
        return status in (Status.PENDING.value, "pending")

    def is_done(self, status: str) -> bool:
        """Check if status indicates completion."""
        return status in (Status.DONE.value, "done", Status.SCRAPED.value, "scraped")
