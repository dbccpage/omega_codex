"""
--- yaml
title: database
file_name: database.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Database module for agents server.

Provides connection management and common database operations.
Supports both sync (psycopg) and async (asyncpg) connections.

STORY-021-003: Added context managers for connection/transaction management.
STORY-021-008: Added TypedDict type hints for query results.
STORY-024-004: Added pool health monitoring for 1000-agent scalability.
"""

import logging
from contextlib import asynccontextmanager, contextmanager
from typing import Generator

import psycopg

from .config import (
    DB_HOST,
    DB_NAME,
    DB_PASSWORD,
    DB_PORT,
    DB_USER,
    ORCHESTRATION_DB,
    POOL_MAX_SIZE,
    POOL_MIN_SIZE,
)
from .types import AgentIdResult, SkillExistsResult

logger = logging.getLogger(__name__)

# Global asyncpg pool (lazy initialized)
_async_pool = None
_orchestration_pool = None


async def get_async_pool():
    """Get or create asyncpg connection pool for async operations.

    Also aliased as get_db_pool() for backwards compatibility.
    """
    global _async_pool
    if _async_pool is None:
        try:
            import asyncpg

            _async_pool = await asyncpg.create_pool(
                host=DB_HOST,
                port=int(DB_PORT),
                database=DB_NAME,
                user=DB_USER,
                password=DB_PASSWORD,
                min_size=POOL_MIN_SIZE,
                max_size=POOL_MAX_SIZE,
            )
            logger.info(f"Created asyncpg pool (min={POOL_MIN_SIZE}, max={POOL_MAX_SIZE})")
        except Exception as e:
            logger.error(f"Failed to create asyncpg pool: {e}")
            return None
    return _async_pool


async def get_orchestration_pool():
    """Get or create asyncpg pool for orchestration DB (workflows schema). Sprint 137."""
    global _orchestration_pool
    if _orchestration_pool is None:
        try:
            import asyncpg

            _orchestration_pool = await asyncpg.create_pool(
                host=DB_HOST,
                port=int(DB_PORT),
                database=ORCHESTRATION_DB,
                user=DB_USER,
                password=DB_PASSWORD,
                min_size=POOL_MIN_SIZE,
                max_size=POOL_MAX_SIZE,
            )
            logger.info(
                "Created orchestration asyncpg pool (min=%s, max=%s)",
                POOL_MIN_SIZE,
                POOL_MAX_SIZE,
            )
        except Exception as e:
            logger.error("Failed to create orchestration pool: %s", e)
            return None
    return _orchestration_pool


async def close_async_pool():
    """Close the asyncpg pools."""
    global _async_pool, _orchestration_pool
    if _async_pool is not None:
        await _async_pool.close()
        _async_pool = None
        logger.info("Closed asyncpg pool")
    if _orchestration_pool is not None:
        await _orchestration_pool.close()
        _orchestration_pool = None
        logger.info("Closed orchestration asyncpg pool")


async def check_pool_health() -> dict:
    """Check pool health and return stats.

    STORY-024-004: Critical for 1000-agent scalability monitoring.

    Returns:
        dict with size, free, used, utilization, min_size, max_size
        Returns None values if pool not available.
    """
    pool = await get_async_pool()
    if pool is None:
        return {
            "size": None,
            "free": None,
            "used": None,
            "utilization": None,
            "min_size": POOL_MIN_SIZE,
            "max_size": POOL_MAX_SIZE,
            "status": "unavailable",
        }

    size = pool.get_size()
    free = pool.get_idle_size()
    used = size - free
    utilization = (used / size * 100) if size > 0 else 0.0

    stats = {
        "size": size,
        "free": free,
        "used": used,
        "utilization": round(utilization, 1),
        "min_size": pool.get_min_size(),
        "max_size": pool.get_max_size(),
        "status": "healthy" if utilization < 80 else "warning" if utilization < 95 else "critical",
    }

    # Log warning if pool is getting saturated
    if utilization >= 80:
        logger.warning(
            "pool_saturation_warning",
            extra={
                "size": size,
                "free": free,
                "used": used,
                "utilization_pct": utilization,
            },
        )

    return stats


def get_db_connection():
    """Get a database connection to the sdlc database."""
    return psycopg.connect(
        host=DB_HOST,
        port=DB_PORT,
        dbname=DB_NAME,
        user=DB_USER,
        password=DB_PASSWORD,
    )


def is_database_available(timeout_seconds: float = 5.0) -> bool:
    """Check if database connection is available.

    DEBT-003: Added explicit timeout to prevent indefinite hangs under WSL2.
    Uses psycopg's connect_timeout parameter for reliable timeout behavior.

    Args:
        timeout_seconds: Maximum time to wait for connection (default 5s).

    Returns:
        True if database is reachable, False otherwise.
    """
    try:
        # Use connect_timeout to prevent indefinite hangs
        conn = psycopg.connect(
            host=DB_HOST,
            port=DB_PORT,
            dbname=DB_NAME,
            user=DB_USER,
            password=DB_PASSWORD,
            connect_timeout=int(timeout_seconds),
        )
        try:
            with conn.cursor() as cur:
                cur.execute("SELECT 1")
                return True
        finally:
            conn.close()
    except Exception:
        return False


# =============================================================================
# Context Managers (STORY-021-003)
# =============================================================================


@contextmanager
def db_transaction() -> Generator[psycopg.Connection, None, None]:
    """Sync context manager for database transactions.

    Automatically commits on success, rolls back on exception,
    and closes the connection in all cases.

    Usage:
        with db_transaction() as conn:
            with conn.cursor() as cur:
                cur.execute("INSERT INTO ...")
        # Auto-commits here

    Raises:
        Exception: Re-raises any exception after rollback.
    """
    conn = get_db_connection()
    try:
        yield conn
        conn.commit()
    except Exception:
        conn.rollback()
        raise
    finally:
        conn.close()


@contextmanager
def db_cursor() -> Generator[psycopg.Cursor, None, None]:
    """Convenience context manager for single-statement queries.

    Provides a cursor directly, handling connection lifecycle.
    Auto-commits on success, rolls back on exception.

    Usage:
        with db_cursor() as cur:
            cur.execute("SELECT * FROM agents.agents WHERE agent_name = %s", (name,))
            row = cur.fetchone()
        # Auto-commits here

    Raises:
        Exception: Re-raises any exception after rollback.
    """
    with db_transaction() as conn:
        with conn.cursor() as cur:
            yield cur


@asynccontextmanager
async def async_db_transaction():
    """Async context manager for database transactions.

    Acquires connection from pool, auto-commits on success,
    rolls back on exception, returns connection to pool.

    Usage:
        async with async_db_transaction() as conn:
            await conn.execute("INSERT INTO ...")
        # Auto-commits here

    Raises:
        RuntimeError: If database pool is not available.
        Exception: Re-raises any exception after rollback.
    """
    pool = await get_async_pool()
    if pool is None:
        raise RuntimeError("Database pool not available")

    async with pool.acquire() as conn:
        tr = conn.transaction()
        await tr.start()
        try:
            yield conn
            await tr.commit()
        except Exception:
            await tr.rollback()
            raise


@asynccontextmanager
async def async_db_cursor():
    """Async convenience context manager for queries.

    Provides connection with transaction handling.
    For asyncpg, the connection itself is used for queries.

    Usage:
        async with async_db_cursor() as conn:
            row = await conn.fetchrow("SELECT * FROM agents.agents WHERE agent_name = $1", name)
        # Auto-commits here

    Raises:
        RuntimeError: If database pool is not available.
        Exception: Re-raises any exception after rollback.
    """
    async with async_db_transaction() as conn:
        yield conn


class DatabaseUnavailableError(Exception):
    """Raised when database is not available for operations."""


def require_database() -> None:
    """Check database availability, raising if unavailable.

    Use at the start of functions that require database access.

    Raises:
        DatabaseUnavailableError: If database is not available.
    """
    if not is_database_available():
        raise DatabaseUnavailableError("Database not available")


# =============================================================================
# Helper Functions
# =============================================================================


def get_agent_id(conn, agent_name: str) -> str | None:
    """Look up agent ID from name.

    STORY-021-008: Type hint for AgentIdResult.
    """
    with conn.cursor() as cur:
        cur.execute(
            "SELECT agent_id FROM agents.agents WHERE agent_name = %s",
            (agent_name,),
        )
        row: AgentIdResult | None = cur.fetchone()  # type: ignore[assignment]
        return str(row[0]) if row else None


def skill_exists(conn, skill_id: str) -> bool:
    """Check if skill exists in database.

    STORY-021-008: Type hint for SkillExistsResult.
    """
    with conn.cursor() as cur:
        cur.execute(
            "SELECT 1 FROM agents.skills WHERE skill_id = %s",
            (skill_id,),
        )
        row: SkillExistsResult | None = cur.fetchone()  # type: ignore[assignment]
        return row is not None


# Backwards compatibility alias
get_db_pool = get_async_pool
