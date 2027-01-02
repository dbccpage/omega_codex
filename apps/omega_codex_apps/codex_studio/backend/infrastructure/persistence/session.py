"""SQLAlchemy 2.0 engine and session factory helpers."""

from __future__ import annotations

from sqlalchemy import Engine, create_engine, event
from sqlalchemy.orm import Session, sessionmaker

from omega_engine_applications.omega_codex_apps.codex_studio.backend.infrastructure.persistence.config import (
    PersistenceConfig,
)


def create_studio_engine(config: PersistenceConfig) -> Engine:
    """Create a synchronous SQLAlchemy 2.0 engine pinned to codex_studio, public search_path."""
    engine = create_engine(
        config.database_url,
        echo=config.echo_sql,
        pool_pre_ping=True,
        future=True,
    )

    @event.listens_for(engine, "connect")
    def _set_search_path(dbapi_connection: object, _connection_record: object) -> None:
        cursor = dbapi_connection.cursor()  # type: ignore[attr-defined]
        cursor.execute(f"SET search_path TO {config.schema_name}, public")
        cursor.close()

    return engine


def create_session_factory(engine: Engine) -> sessionmaker[Session]:
    """Return a configured sessionmaker with expire_on_commit=False."""
    return sessionmaker(bind=engine, autoflush=False, expire_on_commit=False)
