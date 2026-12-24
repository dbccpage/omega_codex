"""
Database Context.

Consolidates database connectivity and interaction logic.
"""

from anomalon_kernel.infrastructure.database_contexts.db_context_postgres import PostgresContext
from anomalon_kernel.infrastructure.database_contexts.context import db_session_scope
from .engine import SessionFactory
from anomalon_kernel.infrastructure.connections.db_connections import (
    DatabaseName,
    DatabaseRegistry,
    PoolConfig,
    get_auth_session,
    get_content_session,
    get_database_registry,
    get_news_session,
    get_pipelines_session,
    get_sdlc_session,
)

__all__ = [
    # Connection types
    "PostgresContext",
    # Context types
    "db_session_scope",
    "SessionFactory",
    # Registry types
    "DatabaseName",
    "PoolConfig",
    "DatabaseRegistry",
    "DatabaseRegistry",
    "get_database_registry",
    # Sessions
    "get_scams_session",
    "get_sdlc_session",
    "get_news_session",
    "get_content_session",
    "get_auth_session",
    "get_pipelines_session",
]
