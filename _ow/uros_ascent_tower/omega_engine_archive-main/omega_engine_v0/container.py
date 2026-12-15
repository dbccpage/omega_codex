"""
Composition Root — Dependency Injection Container.

All wiring happens HERE and NOWHERE ELSE.
Services request interfaces (Protocols/ABCs from domain.ports).
This container binds them to concrete infrastructure implementations.

When we migrate to Rust, each provider method becomes a trait object factory.
The container itself becomes the Rust `AppState` struct.

Usage:
    from anomalon_kernel.application.container import Container

    spine = Container.event_spine()
    registry = Container.database_registry()
    embedder = Container.embedder()
"""

from __future__ import annotations

from functools import lru_cache
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from anomalon_kernel.application.agents.event_spine import EventSpine
    from anomalon_kernel.infrastructure.connections.db_connections import DatabaseRegistry
    from anomalon_kernel.infrastructure.adapters.embedding import EmbeddingAdapter
    from anomalon_kernel.infrastructure.vector_search import VertexVectorSearch


class Container:
    """Singleton-scoped DI container.

    Every method is a factory that lazily creates and caches its dependency.
    All concrete imports are deferred to method bodies to avoid import-time
    side effects (DB connections, API clients, etc.).

    Morphism: Container → (Port → Adapter)
    """

    # ------------------------------------------------------------------
    # Infrastructure — Database
    # ------------------------------------------------------------------

    @staticmethod
    @lru_cache(maxsize=1)
    def database_registry() -> "DatabaseRegistry":
        """Provides the unified async database connection registry."""
        from anomalon_kernel.infrastructure.connections.db_connections import get_database_registry
        return get_database_registry()

    @staticmethod
    @lru_cache(maxsize=1)
    def settings():
        """Provides the application settings singleton."""
        from anomalon_kernel.infrastructure.settings import get_settings
        return get_settings()

    # ------------------------------------------------------------------
    # Infrastructure — Event Spine
    # ------------------------------------------------------------------

    @staticmethod
    @lru_cache(maxsize=1)
    def event_spine() -> "EventSpine":
        """Provides the event spine singleton."""
        from anomalon_kernel.application.agents.event_spine import get_spine
        return get_spine()

    # ------------------------------------------------------------------
    # Infrastructure — Adapters (LLM, Embedding, Vector Search)
    # ------------------------------------------------------------------

    @staticmethod
    @lru_cache(maxsize=1)
    def llm_gateway():
        """Provides the LLM gateway (Gemini/Ollama invoker)."""
        from anomalon_kernel.infrastructure.llm_gateway import LlmGateway
        return LlmGateway()

    @staticmethod
    @lru_cache(maxsize=1)
    def embedder() -> "EmbeddingAdapter":
        """Provides the embedding adapter."""
        from anomalon_kernel.infrastructure.adapters.embedding import EmbeddingAdapter
        return EmbeddingAdapter()

    @staticmethod
    @lru_cache(maxsize=1)
    def vector_search() -> "VertexVectorSearch":
        """Provides the Vertex AI vector search client."""
        from anomalon_kernel.infrastructure.vector_search import VertexVectorSearch
        return VertexVectorSearch()

    # ------------------------------------------------------------------
    # Infrastructure — Persistence
    # ------------------------------------------------------------------

    @staticmethod
    @lru_cache(maxsize=1)
    def blob_store():
        """Provides the blob store for artifact persistence."""
        from anomalon_kernel.infrastructure.persistence.blob_store import BlobStore
        return BlobStore()

    @staticmethod
    @lru_cache(maxsize=1)
    def event_store():
        """Provides the PostgreSQL event store."""
        from anomalon_kernel.infrastructure.persistence.pg_event_store import PgEventStore
        return PgEventStore()

    # ------------------------------------------------------------------
    # Application — Services
    # ------------------------------------------------------------------

    @staticmethod
    @lru_cache(maxsize=1)
    def config_service():
        """Provides the configuration service."""
        from anomalon_kernel.infrastructure.configuration.config_service import ConfigService
        return ConfigService()

    # ------------------------------------------------------------------
    # Teardown
    # ------------------------------------------------------------------

    @classmethod
    async def shutdown(cls) -> None:
        """Dispose all cached resources. Call on app shutdown."""
        registry = cls.database_registry.cache_info()
        if registry.hits > 0 or registry.misses > 0:
            db = cls.database_registry()
            await db.dispose_all()

        # Clear all caches
        for attr_name in dir(cls):
            attr = getattr(cls, attr_name)
            if callable(attr) and hasattr(attr, 'cache_clear'):
                attr.cache_clear()
