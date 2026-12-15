"""
--- yaml
title: db
file_name: db.py
file_location: ~/anomalon/anomalon_kernel/application/services/research/db.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Research Database Connection

Provides SQLAlchemy connection to the cognitive_warfare database
for research orchestration models.
"""

from sqlalchemy import create_engine
from sqlalchemy.orm import sessionmaker

from backend.models.service_base import Base  # noqa: F401 - re-exported for models
from anomalon_kernel.infrastructure.settings import get_settings

# Research schema
SCHEMA = "research"


def get_research_engine():
    """Get SQLAlchemy engine for research database."""
    settings = get_settings()
    return create_engine(
        settings.cognitive_warfare_database_url,
        pool_pre_ping=True,
    )


def get_research_session():
    """Get a new database session for research database."""
    engine = get_research_engine()
    Session = sessionmaker(bind=engine)
    return Session()


# Create engine and session factory
_engine = None
_SessionLocal = None


def init_research_db():
    """Initialize the research database connection."""
    global _engine, _SessionLocal
    settings = get_settings()
    _engine = create_engine(
        settings.cognitive_warfare_database_url,
        pool_pre_ping=True,
    )
    _SessionLocal = sessionmaker(autocommit=False, autoflush=False, bind=_engine)
    return _engine


def get_db():
    """
    Dependency for FastAPI to get research database session.

    Usage:
        @router.get("/projects")
        def get_projects(db: Session = Depends(get_db)):
            return db.query(ResearchProject).all()
    """
    if _SessionLocal is None:
        init_research_db()

    db = _SessionLocal()
    try:
        yield db
    finally:
        db.close()
