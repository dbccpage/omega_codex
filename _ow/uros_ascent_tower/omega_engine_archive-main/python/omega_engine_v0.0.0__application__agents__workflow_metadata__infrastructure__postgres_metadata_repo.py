"""
--- yaml
title: postgres_metadata_repo
file_name: postgres_metadata_repo.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow_metadata/infrastructure/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Repository: only place SQL lives. Uses SQLAlchemy text() for type-safe parameter binding."""

from typing import Any, Final, Sequence

from sqlalchemy import text
from sqlalchemy.ext.asyncio import AsyncEngine

from ..domain.interfaces import IWorkflowMetadataRepository
from ..domain.models import TableColumn


class PostgresMetadataRepository(IWorkflowMetadataRepository):
    """Fetches table structure from information_schema. SQL isolated here."""

    def __init__(self, engine: AsyncEngine) -> None:
        self._engine: Final[AsyncEngine] = engine

    async def get_table_structure(self, schema: str, table_name: str) -> Sequence[TableColumn]:
        query = text(
            """
            SELECT column_name, data_type, is_nullable
            FROM information_schema.columns
            WHERE table_schema = :schema AND table_name = :table_name
            ORDER BY ordinal_position
            """
        )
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
