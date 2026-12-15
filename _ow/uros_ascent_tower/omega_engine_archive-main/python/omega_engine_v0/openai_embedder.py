"""
--- yaml
title: openai_embedder
file_name: openai_embedder.py
file_location: ~/anomalon/anomalon_kernel/application/adapters/adapters/openai_embedder.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

OpenAI Embedder - EmbeddingProtocol implementation for OpenAI API.

Phase 5 of Kernel Boundary Crystallization.

This adapter implements the EmbeddingProtocol from anomalon_kernel.ports,
providing text embeddings via the OpenAI API.

Big O:
    - embed: O(1) local + O(API) network latency
    - embed_batch: O(N) local + O(API) latency where N = batch size
"""

from __future__ import annotations

import os
from typing import Any

from anomalon_kernel.domain.result import Err, Ok, Result
from anomalon_kernel.application.ports import EmbeddingProtocol


class OpenAIEmbedder:
    """EmbeddingProtocol implementation using OpenAI's embedding API.

    Uses text-embedding-3-small by default (1536 dimensions).

    Example:
        embedder = OpenAIEmbedder()
        result = embedder.embed("Hello, world!")
        if result.is_ok:
            vector = result.unwrap()
    """

    # Default model and dimension
    DEFAULT_MODEL = "text-embedding-3-small"
    DEFAULT_DIMENSION = 1536

    def __init__(
        self,
        model: str = DEFAULT_MODEL,
        api_key: str | None = None,
    ) -> None:
        """Initialize OpenAI embedder.

        Args:
            model: OpenAI embedding model name.
            api_key: OpenAI API key (defaults to OPENAI_API_KEY env var).
        """
        self._model = model
        self._api_key = api_key or os.environ.get("OPENAI_API_KEY")
        self._client: Any = None

        # Set dimension based on model
        self._dimension = self._get_model_dimension(model)

    @staticmethod
    def _get_model_dimension(model: str) -> int:
        """Return expected dimension for model."""
        dimensions = {
            "text-embedding-3-small": 1536,
            "text-embedding-3-large": 3072,
            "text-embedding-ada-002": 1536,
        }
        return dimensions.get(model, 1536)

    def _get_client(self) -> Result[Any, str]:
        """Lazy-load OpenAI client."""
        if self._client is not None:
            return Ok(self._client)

        if not self._api_key:
            return Err("OPENAI_API_KEY environment variable not set")

        try:
            from openai import OpenAI

            self._client = OpenAI(api_key=self._api_key)
            return Ok(self._client)
        except ImportError:
            return Err("openai package not installed. Run: pip install openai")
        except Exception as e:
            return Err(f"Failed to initialize OpenAI client: {e}")

    @property
    def dimension(self) -> int:
        """Expected dimension of embedding vectors."""
        return self._dimension

    def embed(self, text: str) -> Result[list[float], str]:
        """Embed a single text string.

        Args:
            text: Text to embed. Must be non-empty.

        Returns:
            Ok(vector) on success
            Err(message) on failure
        """
        if not text or not text.strip():
            return Err("Empty text: cannot embed empty string")

        client_result = self._get_client()
        if client_result.is_err:
            return Err(client_result.unwrap_err())

        client = client_result.unwrap()

        try:
            response = client.embeddings.create(
                model=self._model,
                input=text,
            )
            embedding = response.data[0].embedding
            return Ok(list(embedding))
        except Exception as e:
            return Err(f"OpenAI embedding failed: {e}")

    def embed_batch(self, texts: list[str]) -> Result[list[list[float]], str]:
        """Embed multiple texts in a single call.

        Args:
            texts: List of texts to embed.

        Returns:
            Ok(vectors) on success
            Err(message) on failure
        """
        if not texts:
            return Err("Empty batch: cannot embed empty list")

        # Validate all texts
        for i, text in enumerate(texts):
            if not text or not text.strip():
                return Err(f"Empty text at index {i}")

        client_result = self._get_client()
        if client_result.is_err:
            return Err(client_result.unwrap_err())

        client = client_result.unwrap()

        try:
            response = client.embeddings.create(
                model=self._model,
                input=texts,
            )
            # Sort by index to ensure order matches input
            sorted_data = sorted(response.data, key=lambda x: x.index)
            embeddings = [list(item.embedding) for item in sorted_data]
            return Ok(embeddings)
        except Exception as e:
            return Err(f"OpenAI batch embedding failed: {e}")


# Verify protocol compliance at import time
def _verify_protocol_compliance() -> None:
    """Verify OpenAIEmbedder implements EmbeddingProtocol."""
    embedder = OpenAIEmbedder.__new__(OpenAIEmbedder)
    embedder._dimension = 1536
    assert isinstance(embedder, EmbeddingProtocol), "OpenAIEmbedder must implement EmbeddingProtocol"


_verify_protocol_compliance()


__all__ = ["OpenAIEmbedder"]
