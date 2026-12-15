"""
--- yaml
title: embedding_engine
file_name: embedding_engine.py
file_location: ~/anomalon/anomalon_kernel/application/services/service_lib/components/embedding_engine.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Embedding Engine - Generates vector embeddings for propositions.

Supports:
- OpenAI text-embedding-3-small (primary)
- Voyage AI voyage-3 (fallback)
- Mock mode for testing without API keys

Embeds text as 1536-dimensional vectors for semantic similarity search.

Sprint 064: Cross-Document Relations & Embeddings
"""

from __future__ import annotations

import asyncio
import logging
import os
import threading
from dataclasses import dataclass
from typing import TYPE_CHECKING, ClassVar

import asyncpg

if TYPE_CHECKING:
    import openai
    import voyageai

logger = logging.getLogger(__name__)


@dataclass
class EmbeddingResult:
    """Result of embedding generation."""

    proposition_id: int
    embedding: list[float]
    model: str
    tokens_used: int


class EmbeddingEngine:
    """
    Generates and stores embeddings for propositions.

    This engine does NOT follow the job-based pattern since embeddings
    are generated on-demand or in batch, not from a queue.

    Usage:
        engine = EmbeddingEngine(pool)
        await engine.embed_proposition(proposition_id)
        await engine.embed_batch(proposition_ids)
        await engine.embed_all_pending(batch_size=100)
    """

    # Embedding configuration
    DIMENSIONS: ClassVar[int] = 1536
    MAX_BATCH_SIZE: ClassVar[int] = 100  # OpenAI limit per request
    MAX_TOKENS_PER_REQUEST: ClassVar[int] = 8191  # text-embedding-3-small limit

    # Singleton pattern for thread-safe access
    _instance: "EmbeddingEngine | None" = None
    _lock = threading.Lock()

    def __new__(cls, pool: asyncpg.Pool | None = None) -> "EmbeddingEngine":
        """Thread-safe singleton pattern with double-checked locking."""
        if cls._instance is None:
            with cls._lock:
                # Double-check after acquiring lock
                if cls._instance is None:
                    instance = super().__new__(cls)
                    instance._initialized = False
                    cls._instance = instance
        return cls._instance

    def __init__(self, pool: asyncpg.Pool | None = None) -> None:
        """
        Initialize the embedding engine.

        Args:
            pool: asyncpg connection pool (can be None for mock mode testing)
        """
        if getattr(self, "_initialized", False):
            return

        self.pool = pool
        self._openai_client: openai.AsyncOpenAI | None = None
        self._voyage_client: voyageai.AsyncClient | None = None
        self._mock_mode = False

        # Determine which API to use
        self._setup_api_clients()
        self._initialized = True

    def _setup_api_clients(self) -> None:
        """Set up API clients based on available keys."""
        openai_key = os.environ.get("OPENAI_API_KEY")
        voyage_key = os.environ.get("VOYAGE_API_KEY")

        if openai_key:
            try:
                import openai

                self._openai_client = openai.AsyncOpenAI(api_key=openai_key)
                logger.info("EmbeddingEngine: Using OpenAI text-embedding-3-small")
            except ImportError:
                logger.warning("EmbeddingEngine: openai package not installed")

        if not self._openai_client and voyage_key:
            try:
                import voyageai

                self._voyage_client = voyageai.AsyncClient(api_key=voyage_key)
                logger.info("EmbeddingEngine: Using Voyage AI voyage-3")
            except ImportError:
                logger.warning("EmbeddingEngine: voyageai package not installed")

        if not self._openai_client and not self._voyage_client:
            self._mock_mode = True
            logger.warning(
                "EmbeddingEngine: No API keys found. Running in MOCK mode. "
                "Set OPENAI_API_KEY or VOYAGE_API_KEY for production."
            )

    @property
    def is_mock_mode(self) -> bool:
        """Check if running in mock mode."""
        return self._mock_mode

    @property
    def active_model(self) -> str:
        """Return the active embedding model name."""
        if self._openai_client:
            return "text-embedding-3-small"
        elif self._voyage_client:
            return "voyage-3"
        return "mock"

    async def embed_text(self, text: str) -> list[float]:
        """
        Generate embedding for a single text.

        Args:
            text: Text to embed (will be truncated if too long)

        Returns:
            List of floats (1536 dimensions)
        """
        if self._mock_mode:
            return self._generate_mock_embedding(text)

        # Truncate if needed (rough estimate: 1 token ≈ 4 chars)
        max_chars = self.MAX_TOKENS_PER_REQUEST * 4
        if len(text) > max_chars:
            text = text[:max_chars]

        if self._openai_client:
            return await self._embed_openai([text])
        elif self._voyage_client:
            return await self._embed_voyage([text])

        return self._generate_mock_embedding(text)

    async def embed_texts(self, texts: list[str]) -> list[list[float]]:
        """
        Generate embeddings for multiple texts (batched).

        Args:
            texts: List of texts to embed

        Returns:
            List of embeddings (one per text)
        """
        if not texts:
            return []

        if self._mock_mode:
            return [self._generate_mock_embedding(t) for t in texts]

        # Batch into chunks of MAX_BATCH_SIZE
        results: list[list[float]] = []

        for i in range(0, len(texts), self.MAX_BATCH_SIZE):
            batch = texts[i : i + self.MAX_BATCH_SIZE]

            # Truncate each text
            max_chars = self.MAX_TOKENS_PER_REQUEST * 4
            batch = [t[:max_chars] if len(t) > max_chars else t for t in batch]

            if self._openai_client:
                batch_embeddings = await self._embed_openai_batch(batch)
            elif self._voyage_client:
                batch_embeddings = await self._embed_voyage_batch(batch)
            else:
                batch_embeddings = [self._generate_mock_embedding(t) for t in batch]

            results.extend(batch_embeddings)

            # Rate limiting pause between batches
            if i + self.MAX_BATCH_SIZE < len(texts):
                await asyncio.sleep(0.1)

        return results

    async def _embed_openai(self, texts: list[str]) -> list[float]:
        """Embed using OpenAI API (single text)."""
        embeddings = await self._embed_openai_batch(texts)
        return embeddings[0] if embeddings else []

    async def _embed_openai_batch(self, texts: list[str]) -> list[list[float]]:
        """Embed using OpenAI API (batch)."""
        if not self._openai_client:
            return []

        response = await self._openai_client.embeddings.create(
            model="text-embedding-3-small",
            input=texts,
        )

        return [item.embedding for item in response.data]

    async def _embed_voyage(self, texts: list[str]) -> list[float]:
        """Embed using Voyage AI API (single text)."""
        embeddings = await self._embed_voyage_batch(texts)
        return embeddings[0] if embeddings else []

    async def _embed_voyage_batch(self, texts: list[str]) -> list[list[float]]:
        """Embed using Voyage AI API (batch)."""
        if not self._voyage_client:
            return []

        response = await self._voyage_client.embed(
            texts=texts,
            model="voyage-3",
            input_type="document",
        )

        return response.embeddings

    def _generate_mock_embedding(self, text: str) -> list[float]:
        """
        Generate a deterministic mock embedding for testing.

        Uses a simple hash-based approach to produce consistent
        embeddings for the same input text.
        """
        import hashlib

        # Create deterministic seed from text
        text_hash = hashlib.sha256(text.encode()).hexdigest()

        # Generate 1536 values from hash
        embedding = []
        for i in range(self.DIMENSIONS):
            # Use different parts of the hash for different dimensions
            chunk_hash = hashlib.sha256(f"{text_hash}_{i}".encode()).digest()
            value = int.from_bytes(chunk_hash[:4], "big") / (2**32) * 2 - 1
            embedding.append(value)

        # Normalize to unit length (cosine similarity requirement)
        magnitude = sum(v**2 for v in embedding) ** 0.5
        return [v / magnitude for v in embedding]

    async def embed_proposition(self, proposition_id: int) -> EmbeddingResult | None:
        """
        Generate and store embedding for a single proposition.

        Args:
            proposition_id: ID of the proposition to embed

        Returns:
            EmbeddingResult if successful, None if proposition not found
        """
        if not self.pool:
            raise RuntimeError("No database pool configured")

        async with self.pool.acquire() as conn:
            # Get proposition text
            row = await conn.fetchrow(
                """
                SELECT id, canonical_text
                FROM news.propositions
                WHERE id = $1 AND embedding IS NULL
                """,
                proposition_id,
            )

            if not row:
                logger.debug(f"Proposition {proposition_id} not found or already embedded")
                return None

            # Generate embedding
            text = row["canonical_text"]
            embedding = await self.embed_text(text)

            # Format as pgvector string
            embedding_str = "[" + ",".join(str(v) for v in embedding) + "]"

            # Store embedding
            await conn.execute(
                """
                UPDATE news.propositions
                SET embedding = $2::vector
                WHERE id = $1
                """,
                proposition_id,
                embedding_str,
            )

            return EmbeddingResult(
                proposition_id=proposition_id,
                embedding=embedding,
                model=self.active_model,
                tokens_used=len(text) // 4,  # Rough estimate
            )

    async def embed_batch(self, proposition_ids: list[int]) -> list[EmbeddingResult]:
        """
        Generate and store embeddings for multiple propositions.

        Args:
            proposition_ids: List of proposition IDs to embed

        Returns:
            List of EmbeddingResults for successful embeddings
        """
        if not self.pool:
            raise RuntimeError("No database pool configured")

        results: list[EmbeddingResult] = []

        async with self.pool.acquire() as conn:
            # Get all proposition texts
            rows = await conn.fetch(
                """
                SELECT id, canonical_text
                FROM news.propositions
                WHERE id = ANY($1::bigint[]) AND embedding IS NULL
                ORDER BY id
                """,
                proposition_ids,
            )

            if not rows:
                return []

            # Extract texts and generate embeddings
            texts = [row["canonical_text"] for row in rows]
            embeddings = await self.embed_texts(texts)

            # Store each embedding
            for row, embedding in zip(rows, embeddings, strict=True):
                embedding_str = "[" + ",".join(str(v) for v in embedding) + "]"

                await conn.execute(
                    """
                    UPDATE news.propositions
                    SET embedding = $2::vector
                    WHERE id = $1
                    """,
                    row["id"],
                    embedding_str,
                )

                results.append(
                    EmbeddingResult(
                        proposition_id=row["id"],
                        embedding=embedding,
                        model=self.active_model,
                        tokens_used=len(row["canonical_text"]) // 4,
                    )
                )

        return results

    async def embed_all_pending(self, batch_size: int = 100, limit: int | None = None) -> int:
        """
        Embed all propositions that don't have embeddings yet.

        Args:
            batch_size: Number of propositions per batch
            limit: Maximum total propositions to embed (None for all)

        Returns:
            Number of propositions embedded
        """
        if not self.pool:
            raise RuntimeError("No database pool configured")

        total_embedded = 0

        while True:
            async with self.pool.acquire() as conn:
                # Get next batch of proposition IDs
                query_limit = min(batch_size, limit - total_embedded) if limit else batch_size
                rows = await conn.fetch(
                    """
                    SELECT id
                    FROM news.propositions
                    WHERE embedding IS NULL
                    ORDER BY id
                    LIMIT $1
                    """,
                    query_limit,
                )

                if not rows:
                    break

                proposition_ids = [row["id"] for row in rows]

            # Embed batch
            results = await self.embed_batch(proposition_ids)
            total_embedded += len(results)

            logger.info(f"EmbeddingEngine: Embedded {len(results)} propositions (total: {total_embedded})")

            if limit and total_embedded >= limit:
                break

            # Small delay between batches for rate limiting
            await asyncio.sleep(0.5)

        logger.info(f"EmbeddingEngine: Completed embedding {total_embedded} propositions")
        return total_embedded

    async def find_similar(
        self,
        text: str,
        limit: int = 10,
        min_similarity: float = 0.0,
    ) -> list[dict]:
        """
        Find propositions similar to the given text.

        Args:
            text: Query text to find similar propositions for
            limit: Maximum number of results
            min_similarity: Minimum cosine similarity (0-1)

        Returns:
            List of dicts with proposition_id, canonical_text, similarity
        """
        if not self.pool:
            raise RuntimeError("No database pool configured")

        # Generate embedding for query text
        query_embedding = await self.embed_text(text)
        embedding_str = "[" + ",".join(str(v) for v in query_embedding) + "]"

        async with self.pool.acquire() as conn:
            rows = await conn.fetch(
                """
                SELECT
                    id,
                    canonical_text,
                    1 - (embedding <=> $1::vector) AS similarity
                FROM news.propositions
                WHERE embedding IS NOT NULL
                ORDER BY embedding <=> $1::vector
                LIMIT $2
                """,
                embedding_str,
                limit,
            )

            return [
                {
                    "proposition_id": row["id"],
                    "canonical_text": row["canonical_text"],
                    "similarity": float(row["similarity"]),
                }
                for row in rows
                if row["similarity"] >= min_similarity
            ]

    def get_metrics(self) -> dict:
        """Return engine metrics for monitoring."""
        return {
            "name": "EmbeddingEngine",
            "model": self.active_model,
            "mock_mode": self._mock_mode,
            "dimensions": self.DIMENSIONS,
            "max_batch_size": self.MAX_BATCH_SIZE,
        }
