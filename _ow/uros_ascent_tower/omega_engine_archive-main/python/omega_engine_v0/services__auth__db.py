"""
--- yaml
title: db
file_name: db.py
file_location: ~/anomalon/anomalon_kernel/application/services/auth/db.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Auth Database Connection

Provides SQLAlchemy connection to the app_auth database
for authentication and authorization.
"""

from sqlalchemy import create_engine
from sqlalchemy.orm import sessionmaker

from backend.models.service_base import Base  # noqa: F401 - re-exported for models
from anomalon_kernel.infrastructure.settings import get_settings

__all__ = ["Base", "get_auth_engine", "get_auth_session", "init_auth_db", "get_db"]
# Schema name in the app_auth database
SCHEMA = "auth"


def get_auth_engine():
    """Get SQLAlchemy engine for auth database."""
    settings = get_settings()
    return create_engine(
        settings.auth_database_url,
        pool_pre_ping=True,
    )


def get_auth_session():
    """Get a new database session for auth schema."""
    engine = get_auth_engine()
    Session = sessionmaker(bind=engine)
    return Session()


# Create engine and session factory
_engine = None
_SessionLocal = None


def init_auth_db():
    """Initialize the auth database connection."""
    global _engine, _SessionLocal
    settings = get_settings()
    _engine = create_engine(
        settings.auth_database_url,
        pool_pre_ping=True,
    )
    _SessionLocal = sessionmaker(autocommit=False, autoflush=False, bind=_engine)
    return _engine


def get_db():
    """
    Dependency for FastAPI to get auth schema database session.

    Usage:
        @router.get("/users")
        def get_users(db: Session = Depends(get_db)):
            return db.query(User).all()
    """
    if _SessionLocal is None:
        init_auth_db()

    db = _SessionLocal()
    try:
        yield db
    finally:
        db.close()
