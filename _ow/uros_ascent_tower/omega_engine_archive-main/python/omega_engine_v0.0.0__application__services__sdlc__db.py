"""
--- yaml
title: db
file_name: db.py
file_location: ~/anomalon/anomalon_kernel/application/services/sdlc/db.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
SDLC Database Connection

Provides SQLAlchemy connection to the sdlc database for sprint
orchestration and agent management.
"""

from sqlalchemy import create_engine
from sqlalchemy.orm import sessionmaker

from backend.models.service_base import Base  # noqa: F401 - re-exported for models
from anomalon_kernel.infrastructure.settings import get_settings

# Legacy schema name - tables have been reorganized into agents/sprints schemas
# Keeping for backward compatibility with any remaining references
SCHEMA = "sdlc"


def get_sdlc_engine():
    """Get SQLAlchemy engine for the sdlc database."""
    settings = get_settings()
    return create_engine(
        settings.database_url,
        pool_pre_ping=True,
    )


def get_sdlc_session():
    """Get a new database session for the sdlc database."""
    engine = get_sdlc_engine()
    Session = sessionmaker(bind=engine)
    return Session()


# Create engine and session factory
_engine = None
_SessionLocal = None


def init_sdlc_db():
    """Initialize the sdlc database connection."""
    global _engine, _SessionLocal
    settings = get_settings()
    _engine = create_engine(
        settings.database_url,
        pool_pre_ping=True,
    )
    _SessionLocal = sessionmaker(autocommit=False, autoflush=False, bind=_engine)
    return _engine


def get_db():
    """
    Dependency for FastAPI to get sdlc database session.
    """
    if _SessionLocal is None:
        init_sdlc_db()

    db = _SessionLocal()
    try:
        yield db
    finally:
        db.close()
