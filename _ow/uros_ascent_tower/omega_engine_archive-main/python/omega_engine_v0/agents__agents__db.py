"""
--- yaml
title: db
file_name: db.py
file_location: ~/anomalon/anomalon_kernel/application/agents/agents/db.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Agents Database Connection

Provides SQLAlchemy connection to the agents schema
for agent definitions and hierarchy management.
"""

from sqlalchemy import create_engine
from sqlalchemy.orm import sessionmaker

from sqlalchemy.orm import declarative_base

Base = declarative_base()  # noqa: F401 - re-exported for models
from anomalon_kernel.infrastructure.settings import get_settings

# Public API of this module, including re-exported Base
__all__ = ["Base", "get_agents_engine", "get_agents_session", "init_agents_db", "get_db"]
# Schema name in the sdlc database
SCHEMA = "agents"


def get_agents_engine():
    """Get SQLAlchemy engine for agents schema in sdlc database."""
    settings = get_settings()
    return create_engine(
        settings.sdlc_database_url,
        pool_pre_ping=True,
    )


def get_agents_session():
    """Get a new database session for agents schema."""
    engine = get_agents_engine()
    Session = sessionmaker(bind=engine)
    return Session()


# Create engine and session factory
_engine = None
_SessionLocal = None


def init_agents_db():
    """Initialize the agents schema database connection (sdlc database)."""
    global _engine, _SessionLocal
    settings = get_settings()
    _engine = create_engine(
        settings.sdlc_database_url,
        pool_pre_ping=True,
    )
    _SessionLocal = sessionmaker(autocommit=False, autoflush=False, bind=_engine)
    return _engine


def get_db():
    """
    Dependency for FastAPI to get agents schema database session.

    Usage:
        @router.get("/agents")
        def get_agents(db: Session = Depends(get_db)):
            return db.query(Agent).all()
    """
    if _SessionLocal is None:
        init_agents_db()

    db = _SessionLocal()
    try:
        yield db
    finally:
        db.close()
