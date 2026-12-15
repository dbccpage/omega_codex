"""
--- yaml
title: db
file_name: db.py
file_location: ~/anomalon/anomalon_kernel/application/services/sprints/db.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Sprints Database Connection

Provides SQLAlchemy connection to the sprints schema
for sprint orchestration and ML tracking.
"""

from sqlalchemy import create_engine
from sqlalchemy.orm import sessionmaker

from sqlalchemy.orm import declarative_base

Base = declarative_base()  # noqa: F401 - re-exported for models
from anomalon_kernel.infrastructure.settings import get_settings

__all__ = [
    "Base",
    "get_sprints_engine",
    "get_sprints_session",
    "init_sprints_db",
    "get_db",
]
# Schema name in the sdlc database
SCHEMA = "sprints"


def get_sprints_engine():
    """Get SQLAlchemy engine for sprints schema."""
    settings = get_settings()
    return create_engine(
        settings.database_url,
        pool_pre_ping=True,
    )


def get_sprints_session():
    """Get a new database session for sprints schema."""
    engine = get_sprints_engine()
    Session = sessionmaker(bind=engine)
    return Session()


# Create engine and session factory
_engine = None
_SessionLocal = None


def init_sprints_db():
    """Initialize the sprints schema database connection."""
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
    Dependency for FastAPI to get sprints schema database session.

    Usage:
        @router.get("/sprints")
        def get_sprints(db: Session = Depends(get_db)):
            return db.query(Sprint).all()
    """
    if _SessionLocal is None:
        init_sprints_db()

    db = _SessionLocal()
    try:
        yield db
    finally:
        db.close()
