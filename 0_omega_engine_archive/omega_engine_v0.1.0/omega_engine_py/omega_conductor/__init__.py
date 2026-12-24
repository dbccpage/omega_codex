"""omega_conductor package root — deterministic host conductor kernel for omega-dev."""

from typing import Dict as Dict, List as List, Optional as Optional, Any as Any
import time


class Lease:
    """Repo-relative path lease."""

    def __init__(self, path: str, holder: str, expires_at: float) -> None:
        self.path = path
        self.holder = holder
        self.expires_at = expires_at

    def is_active(self, now: Optional[float] = None) -> bool:
        current_time = now if now is not None else time.time()
        return current_time < self.expires_at


class ItemView:
    """View state of a conductor item."""

    def __init__(
        self, item_id: str, state: str, assigned_agent: Optional[str] = None
    ) -> None:
        self.item_id = item_id
        self.state = state
        self.assigned_agent = assigned_agent


class Protocol:
    """Closed protocol schema loader and validator."""

    def __init__(self) -> None:
        self.gate_verdicts = ["PASS", "FAIL", "REJECT"]
        self.item_states = ["OPEN", "IN_PROGRESS", "CLOSED"]

    def validate_verdict(self, verdict: str) -> bool:
        return verdict in self.gate_verdicts


class Journal:
    """Append-only JSONL event log for conductor state."""

    def __init__(self) -> None:
        self.events: List[Dict[str, Any]] = []

    def append(self, event: Dict[str, Any]) -> None:
        self.events.append(event)

    def read_all(self) -> List[Dict[str, Any]]:
        return list(self.events)


def select_next(items: List[ItemView]) -> Optional[ItemView]:
    """Deterministic next-item selector."""
    for item in items:
        if item.state == "OPEN":
            return item
    return None


__all__ = ["Lease", "ItemView", "Protocol", "Journal", "select_next"]
