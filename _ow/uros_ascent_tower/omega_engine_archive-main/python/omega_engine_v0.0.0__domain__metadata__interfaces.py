"""
--- yaml
title: interfaces
file_name: interfaces.py
file_location: ~/anomalon/anomalon_kernel/domain/metadata/
status: Goo
invariance_level: Tier 3
logic_system: Category Theory / DDD
substrate: Python
---
"""

from typing import Any, Protocol, Sequence

from .models import TableColumn


class ILogger(Protocol):
    """Signal observer: logging without coupling to structlog or any implementation."""

    def info(self, event: str, **kwargs: Any) -> None:
        raise NotImplementedError()

    def warning(self, event: str, **kwargs: Any) -> None:
        raise NotImplementedError()

    def error(self, event: str, error: Exception | None = None, **kwargs: Any) -> None:
        raise NotImplementedError()


# IDatabaseProvider removed as we use global engine/session factory now


class IWorkflowMetadataRepository(Protocol):
    """Repository contract: fetch table structure."""

    async def get_table_structure(self, schema: str, table_name: str) -> Sequence[TableColumn]:
        raise NotImplementedError()


class IResultPresenter(Protocol):
    """Present inspection results."""

    def show(self, schema: str, table: str, columns: Sequence[TableColumn]) -> None:
        raise NotImplementedError()

    def show_missing(self, schema: str, table: str) -> None:
        raise NotImplementedError()
