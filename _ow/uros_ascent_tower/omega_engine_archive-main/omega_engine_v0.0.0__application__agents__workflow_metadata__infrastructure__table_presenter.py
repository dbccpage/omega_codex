"""
--- yaml
title: table_presenter
file_name: table_presenter.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow_metadata/infrastructure/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Presenter: structured log (Seq) + CLI output. No raw print() in run.py."""

import sys
from typing import Any, Final, Sequence

from ..domain.interfaces import ILogger
from ..domain.models import TableColumn


class TablePresenter:
    """Implements IResultPresenter. Logs for Seq; writes human-readable lines to stdout."""

    def __init__(self, log: ILogger) -> None:
        self._log: Final[ILogger] = log

    def show(self, schema: str, table: str, columns: Sequence[TableColumn]) -> None:
        # Structured event for Seq
        self._log.info(
            "check_workflow_table_done",
            table_schema=schema,
            table_name=table,
            column_count=len(columns),
            columns=[
                {
                    "name": c.name,
                    "data_type": c.data_type,
                    "is_nullable": c.is_nullable,
                }
                for c in columns
            ],
        )
        # CLI: human-readable table
        out: Any = sys.stdout
        out.write(f"\nTable: {schema}.{table} (orchestration DB)\n")
        out.write("=" * 80 + "\n")
        out.write(f"{'Column':<30} {'Type':<20} {'Nullable'}\n")
        out.write("=" * 80 + "\n")
        for col in columns:
            null_label = "NULL" if col.is_nullable else "NOT NULL"
            out.write(f"{col.name:<30} {col.data_type:<20} {null_label}\n")
        out.flush()

    def show_missing(self, schema: str, table: str) -> None:
        msg = (
            f"Table {schema}.{table} not found (or has no columns). "
            "Check WORKFLOW_SCHEMA and WORKFLOW_TABLE and that migrations have run."
        )
        self._log.warning("check_workflow_table_missing", schema=schema, table=table)
        sys.stdout.write(f"\n{msg}\n")
        sys.stdout.flush()
