"""
--- yaml
title: interfaces
file_name: interfaces.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow_metadata/domain/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Abstract contracts (Protocols). Application depends on these, not on concrete IO."""

from typing import Any, Protocol, Sequence

from .models import TableColumn


class ILogger(Protocol):
    """Signal observer: logging without coupling to structlog or any implementation."""

    def info(self, event: str, **kwargs: Any) -> None: ...

    def warning(self, event: str, **kwargs: Any) -> None: ...

    def error(self, event: str, error: Exception | None = None, **kwargs: Any) -> None: ...


# IDatabaseProvider removed


class IWorkflowMetadataRepository(Protocol):
    """Repository contract: fetch table structure. Caller does not care how."""

    async def get_table_structure(self, schema: str, table_name: str) -> Sequence[TableColumn]:
        """Return column metadata for the given schema.table."""
        ...


class IResultPresenter(Protocol):
    """Present inspection results. Output goes through logger (Seq) and optionally CLI."""

    def show(self, schema: str, table: str, columns: Sequence[TableColumn]) -> None:
        """Emit table structure (structured log + CLI)."""
        ...

    def show_missing(self, schema: str, table: str) -> None:
        """Emit missing-table message (structured log + CLI)."""
        ...
