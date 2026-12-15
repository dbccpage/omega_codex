"""
--- yaml
title: run
file_name: run.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow_metadata/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Entry point: Composition Root. Uses anomalon_kernel for config, infra, and app."""

import asyncio
from typing import Final, Sequence

from anomalon_kernel.application.metadata import TableMetadataInspector
from anomalon_kernel.domain.metadata import ILogger
from anomalon_kernel.domain.metadata.models import TableColumn
from anomalon_kernel.infrastructure.configuration.config_service import ConfigService
from anomalon_kernel.infrastructure.logging import StructLogService
from anomalon_kernel.infrastructure.database.engine import engine
from anomalon_kernel.infrastructure.persistence.postgres_metadata_repo import (
    PostgresMetadataRepository,
)
from anomalon_kernel.interfaces.ui.table_presenter import TablePresenter


async def main() -> None:
    config: Final[ConfigService] = ConfigService()
    log: Final[ILogger] = StructLogService("workflow_metadata")

    columns: Sequence[TableColumn] = []

    try:
        # engine is imported globally from .engine
        repo = PostgresMetadataRepository(engine)
        inspector = TableMetadataInspector(repo, log)
        columns = await inspector.inspect(config.get_workflow_schema(), config.get_workflow_table())
    except Exception as e:
        log.error("system_fault", error=e)
        return
    finally:
    finally:
        await engine.dispose()

    presenter = TablePresenter(log)
    if not columns:
        presenter.show_missing(config.get_workflow_schema(), config.get_workflow_table())
    else:
        presenter.show(
            config.get_workflow_schema(),
            config.get_workflow_table(),
            columns,
        )


if __name__ == "__main__":
    asyncio.run(main())
