"""
--- yaml
title: Embedding Protocol
file_name: embedding.py
file_location: ~/anomalon/anomalon_kernel/ports/
status: Crystallized
invariance_level: Tier 0 (Boundary)
logic_system: Category Theory / Protocol
substrate: Python
---

Protocol for text embedding operations.

This protocol defines the boundary between pure kernel logic (vector search,
similarity operations) and impure I/O (API calls to embedding providers).

The kernel depends on this protocol; adapters implement it.

Big O: Protocol definition is O(1) at import time.

References:
    - Mac Lane, S. "Categories for the Working Mathematician" (1971)
    - Hexagonal Architecture (Ports & Adapters)
"""

from __future__ import annotations

from typing import Protocol, runtime_checkable

from anomalon_kernel.domain.primitives.result import Result


@runtime_checkable
class EmbeddingProtocol(Protocol):
    """Protocol for text embedding operations.

    Implementations of this protocol handle the impure operation of calling
    external embedding APIs (OpenAI, Vertex AI, local models) and returning
    vector representations.

    The kernel's VertexVectorSearch and other vector operations depend on this
    protocol rather than concrete implementations.

    Example implementations:
        - backend.adapters.openai_embedder.OpenAIEmbedder
        - backend.adapters.vertex_embedder.VertexEmbedder
        - backend.adapters.sentence_transformer.LocalEmbedder

    Invariants:
        - All returned vectors have consistent dimension (provider-specific)
        - Empty text inputs return Err
        - Vector dimensions match EXPECTED_DIMENSION

    Big O:
        - embed: O(1) local + O(API) network latency
        - embed_batch: O(N) local + O(API) network latency where N = batch size
    """

    @property
    def dimension(self) -> int:
        """Expected dimension of embedding vectors."""
        ...

    def embed(self, text: str) -> Result[list[float], str]:
        """Embed a single text string into a vector.

        Args:
            text: Text to embed. Must be non-empty.

        Returns:
            Ok(vector) on success, where vector has length == self.dimension
            Err(message) on failure (empty text, API error, etc.)

        Big O: O(1) local + O(API) network latency
        """
        ...

    def embed_batch(self, texts: list[str]) -> Result[list[list[float]], str]:
        """Embed multiple texts in a single call.

        More efficient than calling embed() in a loop for most providers.

        Args:
            texts: List of texts to embed. Each must be non-empty.

        Returns:
            Ok(vectors) on success, where each vector has length == self.dimension
            Err(message) on failure (empty batch, API error, etc.)

        Big O: O(N) local + O(API) network latency where N = len(texts)
        """
        ...


__all__ = [
    "EmbeddingProtocol",
]
