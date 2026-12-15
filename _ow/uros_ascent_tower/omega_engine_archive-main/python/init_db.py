"""
--- yaml
title: init_db
file_name: init_db.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/database/init_db.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Initialize database tables and seed data.

Run this script to create all schema tables and populate with initial data.

Usage:
    python -m backend.init_db
"""


from sqlalchemy import text

# Import models from schema modules to register them with Base.metadata
# This ensures create_all() includes all tables across schemas
from backend.agents import models as agents_models  # noqa: F401
from backend.auth import models as auth_models  # noqa: F401
from backend.auth import models as auth_models  # noqa: F401
from anomalon_kernel.infrastructure.logging import models as logging_models # noqa: F401
from anomalon_kernel.infrastructure.database.engine import engine  # type: ignore[attr-defined]
from anomalon_kernel.infrastructure.logging.logging_config import get_logger

from backend.models.service_base import Base

log = get_logger(__name__)


def init_database():
    """Create all schemas and tables defined in models."""
    # engine imported globally
    # Create all required schemas first (in separate transaction)
    # Hardcoded schema names to prevent SQL injection
    schemas = ["ops", "agents", "auth", "agent_skills", "sprints"]
    log.info("Creating schemas", schemas=schemas)

    # Whitelist of allowed schema names
    ALLOWED_SCHEMAS = {"ops", "agents", "auth", "agent_skills", "sprints"}

    with engine.connect() as conn:
        for schema in schemas:
            # Validate schema name against whitelist
            if schema not in ALLOWED_SCHEMAS:
                raise ValueError(f"Invalid schema name: {schema}")
            # Safe to use f-string since schema is validated against whitelist
            conn.execute(text(f"CREATE SCHEMA IF NOT EXISTS {schema}"))
        conn.commit()

    log.info("Creating database tables...")
    Base.metadata.create_all(bind=engine)
    log.info("Tables created successfully")


def drop_database():
    """Drop all tables (use with caution!)."""
    log.info("Dropping all tables...")
    # engine imported globally
    Base.metadata.drop_all(bind=engine)
    log.info("Tables dropped")


if __name__ == "__main__":
    init_database()

    log.info("Database initialization complete!")
