"""
--- yaml
title: db_context_postgres
file_name: db_context_postgres.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/database_contexts/db_context_postgres.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Postgres Connection Context.

Provides an asynchronous SQLAlchemy engine wrapper for Postgres connections.
Consolidates previous usages of PostgresConnectionService.
"""

from typing import Final

from sqlalchemy.ext.asyncio import AsyncEngine, create_async_engine
from anomalon_kernel.infrastructure.connections.db_connections import settings

class PostgresContext:
    """
    Async Postgres Context Manager.
    
    Wraps the SQLAlchemy AsyncEngine.
    """

    def __init__(self, connection_string: str | None = None, echo: bool | None = None):
        """
        Initialize the Postgres Context.
        
        Args:
            connection_string: Optional override. Defaults to settings.
            echo: Optional override. Defaults to settings.
        """
        self.connection_string = connection_string or settings.database_url
        self.echo = echo if echo is not None else settings.echo
        
        self._engine: Final[AsyncEngine] = create_async_engine(
            self.connection_string,
            echo=self.echo,
            pool_size=settings.pool_size,
            max_overflow=settings.max_overflow,
            pool_timeout=settings.pool_timeout,
            pool_recycle=settings.pool_recycle,
            pool_pre_ping=True,
        )

    @property
    def engine(self) -> AsyncEngine:
        """Get the underlying AsyncEngine."""
        return self._engine

    async def get_engine(self) -> AsyncEngine:
        """
        Get the AsyncEngine (async-compatible interface).
        
        Retained for compatibility with existing PostgresConnectionService patterns,
        but property usage is preferred.
        """
        return self._engine

    async def shutdown(self) -> None:
        """Dispose of the connection pool."""
        await self._engine.dispose()

    async def __aenter__(self) -> "PostgresContext":
        return self

    async def __aexit__(self, exc_type, exc_val, exc_tb) -> None:
        await self.shutdown()
