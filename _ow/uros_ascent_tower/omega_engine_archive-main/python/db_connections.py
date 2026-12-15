"""
--- yaml
title: db_connections
file_name: db_connections.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/connections/db_connections.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Unified Database Connection Registry.

Combines connection settings (Pydantic) and the database registry into a single
module. No ORM — pure Pydantic for configuration, raw asyncpg via SQLAlchemy Core
for connection pooling.

Supported databases:
- scams: Main application database (scam detection)
- sdlc: Sprint orchestration database (agents, evaluations)
- news: News pipeline database (scrapes, claims)
- content: Content Factory database (Aletheia Council)
- auth: Authentication database (users, api_keys)
- pipelines: Engine orchestration database
- cognitive_warfare: Cognitive warfare database
"""

from __future__ import annotations

from contextlib import asynccontextmanager
from functools import lru_cache
from typing import AsyncGenerator, Literal

from pydantic import BaseModel, Field
from pydantic_settings import BaseSettings, SettingsConfigDict
from sqlalchemy.ext.asyncio import AsyncEngine, AsyncSession, async_sessionmaker, create_async_engine


# ---------------------------------------------------------------------------
# 1. Settings (Pydantic)
# ---------------------------------------------------------------------------

class DbSettings(BaseSettings):
    """Database configuration loaded from environment / .env file."""

    model_config = SettingsConfigDict(
        env_file=".env",
        env_file_encoding="utf-8",
        extra="ignore",
    )

    database_url: str = Field(..., validation_alias="DATABASE_URL")
    echo: bool = Field(default=False, validation_alias="SQLALCHEMY_ECHO")
    pool_size: int = Field(default=10, validation_alias="DB_POOL_SIZE")
    max_overflow: int = Field(default=20, validation_alias="DB_MAX_OVERFLOW")
    pool_timeout: int = Field(default=30, validation_alias="DB_POOL_TIMEOUT")
    pool_recycle: int = Field(default=1800, validation_alias="DB_POOL_RECYCLE")


@lru_cache(maxsize=1)
def get_db_settings() -> DbSettings:
    """Singleton accessor for database settings."""
    return DbSettings()


# Backward-compatible alias
settings = get_db_settings()


# ---------------------------------------------------------------------------
# 2. Pool Configuration (Pydantic model, no ORM)
# ---------------------------------------------------------------------------

class PoolConfig(BaseModel):
    """Connection pool configuration for a database."""

    pool_size: int = Field(default=10, description="Connections to keep in pool")
    max_overflow: int = Field(default=20, description="Extra connections beyond pool_size")
    pool_pre_ping: bool = Field(default=True, description="Verify connections before use")
    pool_timeout: int = Field(default=30, description="Seconds to wait for a connection")
    pool_recycle: int = Field(default=1800, description="Seconds before connection is recycled")
    echo: bool = Field(default=False, description="Enable SQL query logging")

    @classmethod
    def from_settings(cls, db_settings: DbSettings | None = None) -> PoolConfig:
        """Build pool config from DbSettings."""
        s = db_settings or get_db_settings()
        return cls(
            pool_size=s.pool_size,
            max_overflow=s.max_overflow,
            pool_timeout=s.pool_timeout,
            pool_recycle=s.pool_recycle,
            echo=s.echo,
        )


# ---------------------------------------------------------------------------
# 3. Database Name type
# ---------------------------------------------------------------------------

DatabaseName = Literal[
    "scams", "sdlc", "news", "content", "auth", "pipelines", "cognitive_warfare"
]


# ---------------------------------------------------------------------------
# 4. Database Registry (no ORM, SQLAlchemy Core engine only)
# ---------------------------------------------------------------------------

class DatabaseRegistry:
    """Unified registry for async database connections.

    Provides lazy initialization and centralized access to all database
    connections. Each engine is created on first access and cached.

    Usage::

        registry = get_database_registry()
        async with registry.get_session("sdlc") as session:
            result = await session.execute(text("SELECT 1"))
    """

    def __init__(self) -> None:
        self._engines: dict[DatabaseName, AsyncEngine] = {}
        self._session_factories: dict[DatabaseName, async_sessionmaker[AsyncSession]] = {}

    def _resolve_url(self, db: DatabaseName) -> str:
        """Map a database name to its async connection URL."""
        from anomalon_kernel.infrastructure.settings import get_settings

        app_settings = get_settings()

        url_map: dict[DatabaseName, str] = {
            "scams": app_settings.database_url_async,
            "sdlc": app_settings.sdlc_database_url.replace("+psycopg", "+asyncpg"),
            "news": app_settings.news_database_url.replace("+psycopg", "+asyncpg"),
            "content": app_settings.database_url_async.replace(
                f"/{app_settings.pg_db}", "/content"
            ),
            "auth": app_settings.auth_database_url.replace("+psycopg", "+asyncpg"),
            "pipelines": app_settings.orchestration_database_url.replace("+psycopg", "+asyncpg"),
            "cognitive_warfare": app_settings.cognitive_warfare_database_url.replace(
                "+psycopg", "+asyncpg"
            ),
        }
        return url_map.get(db, app_settings.database_url_async)

    def _get_engine(self, db: DatabaseName) -> AsyncEngine:
        """Get or create an AsyncEngine for a database (lazy)."""
        if db not in self._engines:
            pool = PoolConfig.from_settings()
            self._engines[db] = create_async_engine(
                self._resolve_url(db),
                echo=pool.echo,
                pool_size=pool.pool_size,
                max_overflow=pool.max_overflow,
                pool_timeout=pool.pool_timeout,
                pool_recycle=pool.pool_recycle,
                pool_pre_ping=pool.pool_pre_ping,
            )
        return self._engines[db]

    def _get_session_factory(self, db: DatabaseName) -> async_sessionmaker[AsyncSession]:
        """Get or create a session factory for a database."""
        if db not in self._session_factories:
            self._session_factories[db] = async_sessionmaker(
                bind=self._get_engine(db),
                autoflush=False,
                expire_on_commit=False,
                class_=AsyncSession,
            )
        return self._session_factories[db]

    @asynccontextmanager
    async def get_session(self, db: DatabaseName) -> AsyncGenerator[AsyncSession, None]:
        """Get a database session as an async context manager."""
        factory = self._get_session_factory(db)
        async with factory() as session:
            yield session

    async def get_session_dependency(self, db: DatabaseName) -> AsyncGenerator[AsyncSession, None]:
        """FastAPI dependency for database sessions."""
        factory = self._get_session_factory(db)
        async with factory() as session:
            yield session

    async def dispose_all(self) -> None:
        """Dispose all engine connections."""
        for engine in self._engines.values():
            await engine.dispose()
        self._engines.clear()
        self._session_factories.clear()


# ---------------------------------------------------------------------------
# 5. Singleton
# ---------------------------------------------------------------------------

@lru_cache(maxsize=1)
def get_database_registry() -> DatabaseRegistry:
    """Get the singleton DatabaseRegistry instance."""
    return DatabaseRegistry()


# ---------------------------------------------------------------------------
# 6. Convenience session helpers (FastAPI dependencies)
# ---------------------------------------------------------------------------

async def get_sdlc_session() -> AsyncGenerator[AsyncSession, None]:
    """FastAPI dependency for sdlc database session."""
    async for session in get_database_registry().get_session_dependency("sdlc"):
        yield session


async def get_news_session() -> AsyncGenerator[AsyncSession, None]:
    """FastAPI dependency for news database session."""
    async for session in get_database_registry().get_session_dependency("news"):
        yield session


async def get_content_session() -> AsyncGenerator[AsyncSession, None]:
    """FastAPI dependency for content database session."""
    async for session in get_database_registry().get_session_dependency("content"):
        yield session


async def get_auth_session() -> AsyncGenerator[AsyncSession, None]:
    """FastAPI dependency for auth database session."""
    async for session in get_database_registry().get_session_dependency("auth"):
        yield session


async def get_pipelines_session() -> AsyncGenerator[AsyncSession, None]:
    """FastAPI dependency for pipelines database session."""
    async for session in get_database_registry().get_session_dependency("pipelines"):
        yield session


async def get_cognitive_warfare_session() -> AsyncGenerator[AsyncSession, None]:
    """FastAPI dependency for cognitive_warfare database session."""
    async for session in get_database_registry().get_session_dependency("cognitive_warfare"):
        yield session
