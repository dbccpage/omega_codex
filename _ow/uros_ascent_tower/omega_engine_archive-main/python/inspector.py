"""
--- yaml
title: inspector
file_name: inspector.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow_metadata/application/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Inspector: application logic. Receives Data Provider and Signal Observer via constructor."""

from typing import Final, Sequence

from ..domain.interfaces import ILogger, IWorkflowMetadataRepository
from ..domain.models import TableColumn


class TableMetadataInspector:
    """Inspects table structure. Does not know about env vars, connection strings, or structlog."""

    def __init__(
        self,
        repo: IWorkflowMetadataRepository,
        logger: ILogger,
    ) -> None:
        self._repo: Final[IWorkflowMetadataRepository] = repo
        self._logger: Final[ILogger] = logger

    async def inspect(self, schema: str, table: str) -> Sequence[TableColumn]:
        self._logger.info("check_workflow_table_start", schema=schema, table=table)
        return await self._repo.get_table_structure(schema, table)
