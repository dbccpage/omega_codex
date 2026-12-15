"""
--- yaml
title: cache
file_name: cache.py
file_location: ~/anomalon/anomalon_kernel/agents/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Request-scoped caching for agents server.

STORY-023-006: Provides in-memory caching for frequently accessed data
within a single request/operation boundary. Cache is automatically cleared
after each MCP tool call completes.

This reduces redundant database queries during agent prompt generation
where the same data (skills, agent metadata) may be needed multiple times.

Usage:
    from .cache import request_cache

    # In handler:
    skills = request_cache.get("skills", agent_name)
    if skills is None:
        skills = get_agent_skills_from_db(agent_name)
        request_cache.set("skills", agent_name, skills)

    # At end of request:
    request_cache.clear()
"""

import logging
from collections.abc import Hashable
from typing import Any

logger = logging.getLogger(__name__)


class RequestScopedCache:
    """Simple in-memory cache for request-scoped data.

    This cache stores data that should persist only within a single
    request/operation. It must be manually cleared at request boundaries.

    Thread-safety: This is NOT thread-safe. Each MCP server process
    should have its own cache instance.
    """

    def __init__(self) -> None:
        """Initialize empty cache."""
        self._cache: dict[str, dict[Hashable, Any]] = {}
        self._hits = 0
        self._misses = 0

    def get(self, namespace: str, key: Hashable) -> Any | None:
        """Get a value from cache.

        Args:
            namespace: Category of cached data (e.g., "skills", "agents")
            key: Unique identifier within namespace

        Returns:
            Cached value if found, None otherwise
        """
        if namespace in self._cache and key in self._cache[namespace]:
            self._hits += 1
            logger.debug(f"Cache HIT: {namespace}:{key}")
            return self._cache[namespace][key]

        self._misses += 1
        logger.debug(f"Cache MISS: {namespace}:{key}")
        return None

    def set(self, namespace: str, key: Hashable, value: Any) -> None:
        """Store a value in cache.

        Args:
            namespace: Category of cached data
            key: Unique identifier within namespace
            value: Data to cache
        """
        if namespace not in self._cache:
            self._cache[namespace] = {}
        self._cache[namespace][key] = value
        logger.debug(f"Cache SET: {namespace}:{key}")

    def clear(self) -> None:
        """Clear all cached data.

        Call this at the end of each request/operation to prevent
        stale data from persisting across requests.
        """
        entries = sum(len(ns) for ns in self._cache.values())
        self._cache.clear()
        if entries > 0:
            logger.debug(f"Cache CLEARED: {entries} entries removed")

    def clear_namespace(self, namespace: str) -> None:
        """Clear only a specific namespace.

        Args:
            namespace: Category of cached data to clear
        """
        if namespace in self._cache:
            count = len(self._cache[namespace])
            del self._cache[namespace]
            logger.debug(f"Cache namespace '{namespace}' cleared: {count} entries")

    def stats(self) -> dict[str, int | float]:
        """Get cache statistics.

        Returns:
            Dictionary with hits, misses, and hit rate
        """
        total = self._hits + self._misses
        hit_rate = (self._hits / total * 100) if total > 0 else 0.0
        return {
            "hits": self._hits,
            "misses": self._misses,
            "total": total,
            "hit_rate_percent": round(hit_rate, 1),
            "entries": sum(len(ns) for ns in self._cache.values()),
        }

    def reset_stats(self) -> None:
        """Reset hit/miss counters."""
        self._hits = 0
        self._misses = 0


# Global request cache instance
# Each MCP tool handler should call request_cache.clear() after completing
request_cache = RequestScopedCache()


def cached_get_agent_skills(agent_name: str, fetch_fn) -> list[dict] | None:
    """Get agent skills with caching.

    Convenience wrapper that handles cache get/set pattern.

    Args:
        agent_name: Agent to get skills for
        fetch_fn: Function to call on cache miss (should take agent_name)

    Returns:
        Agent skills list or None
    """
    cached = request_cache.get("skills", agent_name)
    if cached is not None:
        return cached

    result = fetch_fn(agent_name)
    if result is not None:
        request_cache.set("skills", agent_name, result)
    return result


def get_cache_stats() -> dict[str, int | float]:
    """Get cache statistics for health check.

    STORY-080-003: Expose cache stats for health_check tool.

    Returns:
        Dictionary with size, hits, and misses
    """
    stats = request_cache.stats()
    return {
        "size": stats.get("entries", 0),
        "hits": stats.get("hits", 0),
        "misses": stats.get("misses", 0),
    }
