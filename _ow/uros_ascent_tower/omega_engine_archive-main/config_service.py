"""
--- yaml
title: config_service
file_name: config_service.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/configuration/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

import os
from typing import Final

from sqlalchemy.engine import URL


class ConfigService:
    """Environment-derived configuration. Implements IConfigService contract."""

    def __init__(self) -> None:
        from anomalon_kernel.infrastructure.settings import get_settings
        settings = get_settings()
        # Use the async URL from settings, or render one if needed. 
        # The original code made a postgresql+asyncpg URL.
        # settings.database_url_async provides exactly that.
        self._db_url: Final[str] = settings.database_url_async
        self._workflow_schema: Final[str] = os.getenv("WORKFLOW_SCHEMA", "workflows")
        self._workflow_table: Final[str] = os.getenv("WORKFLOW_TABLE", "workflow_instances")

    def _build_db_url(self) -> str:
        # Deprecated: logic moved to settings.py
        return self._db_url

    def get_database_url(self) -> str:
        return self._db_url

    def get_workflow_schema(self) -> str:
        return self._workflow_schema

    def get_workflow_table(self) -> str:
        return self._workflow_table

    def get_anthropic_model(self) -> str:
        from anomalon_kernel.infrastructure.settings import get_settings
        return get_settings().anthropic_model_001 or "claude-3-5-sonnet-20241022"
