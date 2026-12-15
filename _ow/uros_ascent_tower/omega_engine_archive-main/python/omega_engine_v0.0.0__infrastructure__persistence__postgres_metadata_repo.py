"""
--- yaml
title: postgres_metadata_repo
file_name: postgres_metadata_repo.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/persistence/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from typing import Any, Final, Sequence

from sqlalchemy import text
from sqlalchemy.ext.asyncio import AsyncEngine

from anomalon_kernel.domain.metadata import IWorkflowMetadataRepository
from anomalon_kernel.domain.metadata.models import TableColumn

from .queries import SQL_TABLE_STRUCTURE


class PostgresMetadataRepository(IWorkflowMetadataRepository):
    """Fetches table structure. SQL isolated in postgres_context."""

    def __init__(self, engine: AsyncEngine) -> None:
        self._engine: Final[AsyncEngine] = engine

    async def get_table_structure(self, schema: str, table_name: str) -> Sequence[TableColumn]:
        query = text(SQL_TABLE_STRUCTURE)
        async with self._engine.connect() as conn:
            result: Any = await conn.execute(query, {"schema": schema, "table_name": table_name})
            rows: Sequence[Any] = result.all()
            return [
                TableColumn(
                    name=str(row[0]),
                    data_type=str(row[1]),
                    is_nullable=str(row[2]).upper() == "YES",
                )
                for row in rows
            ]
