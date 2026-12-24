"""
--- yaml
title: config
file_name: config.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow_metadata/domain/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Configuration: single source of truth for env. Validated, mockable for tests."""

import os
from dataclasses import dataclass


@dataclass(frozen=True)
class Settings:
    """Workflow metadata inspection settings. Load once from env; pass into main."""

    db_url: str
    schema: str
    table: str

    @classmethod
    def load_from_env(cls) -> "Settings":
        """Build settings from environment. Single place for os.getenv."""
        host = os.getenv("PG_HOST", "localhost")
        port = os.getenv("PG_PORT", "5432")
        user = os.getenv("PG_USER", "postgres")
        password = os.getenv("PG_PASSWORD", "password")
        db = os.getenv("ORCHESTRATION_DB", "orchestration")
        db_url = f"postgresql+asyncpg://{user}:{password}@{host}:{port}/{db}"
        schema = os.getenv("WORKFLOW_SCHEMA", "workflows")
        table = os.getenv("WORKFLOW_TABLE", "workflow_instances")
        return cls(db_url=db_url, schema=schema, table=table)
