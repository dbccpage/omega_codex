"""
--- yaml
title: table_presenter
file_name: table_presenter.py
file_location: ~/anomalon/anomalon_kernel/ui/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import sys
from typing import Any, Final, Sequence

from anomalon_kernel.domain.metadata import ILogger
from anomalon_kernel.domain.metadata.models import TableColumn


class TablePresenter:
    """Implements IResultPresenter. Logs for Seq; writes human-readable lines to stdout."""

    def __init__(self, log: ILogger) -> None:
        self._log: Final[ILogger] = log

    def show(self, schema: str, table: str, columns: Sequence[TableColumn]) -> None:
        self._log.info(
            "check_workflow_table_done",
            table_schema=schema,
            table_name=table,
            column_count=len(columns),
            columns=[{"name": c.name, "data_type": c.data_type, "is_nullable": c.is_nullable} for c in columns],
        )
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
        self._log.warning("check_workflow_table_missing", schema=schema, table=table)
        msg = (
            f"Table {schema}.{table} not found (or has no columns). "
            "Check WORKFLOW_SCHEMA and WORKFLOW_TABLE and that migrations have run."
        )
        sys.stdout.write(f"\n{msg}\n")
        sys.stdout.flush()
