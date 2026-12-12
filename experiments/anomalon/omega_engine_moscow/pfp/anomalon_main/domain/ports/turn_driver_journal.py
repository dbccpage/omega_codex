"""Turn Driver Journal Port Protocol. AuthorityEffect: None."""

from __future__ import annotations

from typing import Any, Protocol

from omega_engine_operations.domain.rop.result import Refusal, Result


class ITurnDriverJournal(Protocol):
    """Protocol for persisting turn driver execution trace and cemetery records."""

    @property
    def ddc_trace_path(self) -> Any:
        """Absolute or relative path to the ddc_trace.jsonl file."""
        ...

    @property
    def cemetery_path(self) -> Any:
        """Absolute or relative path to the cemetery.jsonl file."""
        ...

    def record_step(self, row: dict[str, Any]) -> Result[None, Refusal]:
        """Safely append an accepted step row to the execution trace."""
        ...

    def record_cemetery(self, row: dict[str, Any]) -> Result[None, Refusal]:
        """Safely append a refused or quarantined candidate row to the cemetery."""
        ...
