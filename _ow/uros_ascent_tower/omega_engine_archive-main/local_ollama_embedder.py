"""
--- yaml
title: Local Ollama Embedding Adapter
file_name: local_ollama_embedder.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/adapters/
status: Crystal
invariance_level: Tier 2 (Substrate)
logic_system: REST / Linear Algebra
substrate: Python / Ollama
---

Concrete implementation of EmbeddingProtocol using a local Ollama instance.
Provides Sovereign AI capabilities (Rule 039: Sovereign Hardware).

References:
    - https://github.com/ollama/ollama/blob/main/docs/api.md#generate-embeddings
"""

from __future__ import annotations

import logging
from typing import Final

import requests

from anomalon_kernel.domain.primitives.result import Err, Ok, Result

logger = logging.getLogger(__name__)

# Default to standard Ollama port
OLLAMA_BASE_URL: Final = "http://localhost:11434"
DEFAULT_MODEL: Final = "codegemma:2b"

class LocalOllamaEmbedder:
    """
    Sovereign Embeddings via local Ollama instance.
    Implements EmbeddingProtocol.
    """

    def __init__(self, model_name: str = DEFAULT_MODEL, base_url: str = OLLAMA_BASE_URL) -> None:
        self.model_name = model_name
        self.service_base_url = base_url.rstrip("/")
        self._dimension: int | None = None

        # Eagerly fetch dimension on init to fail fast if offline
        self._fetch_dimension()

    def _fetch_dimension(self) -> None:
        """Ping the model to determine vector dimension."""
        try:
            res = self.embed("warmup")
            if isinstance(res, Ok):
                self._dimension = len(res.value)
                logger.info(f"Ollama '{self.model_name}' active. Dimension: {self._dimension}")
            else:
                logger.warning(f"Ollama warmup failed: {res.error}")
        except Exception as e:
            logger.warning(f"Ollama connection failed at init: {e}")

    @property
    def dimension(self) -> int:
        """Return the embedding dimension. 
        If unknown (lazy init failed), try once more or default to 0 (which will cause downstream errors)."""
        if self._dimension is not None:
            return self._dimension

        # Lazy retry
        self._fetch_dimension()
        return self._dimension or 0

    def embed(self, text: str) -> Result[list[float], str]:
        """Embed a single string via Ollama API."""
        if not text:
            return Err("Empty text")

        url = f"{self.service_base_url}/api/embeddings"
        payload = {
            "model": self.model_name,
            "prompt": text,
        }

        try:
            response = requests.post(url, json=payload, timeout=30)
            if response.status_code != 200:
                return Err(f"Ollama API Error {response.status_code}: {response.text}")

            data = response.json()
            embedding = data.get("embedding")

            if not embedding:
                return Err("Ollama response missing 'embedding' field")

            # Cache dimension if not set
            if self._dimension is None:
                self._dimension = len(embedding)

            return Ok(embedding)

        except requests.exceptions.RequestException as e:
            return Err(f"Ollama Connection Error: {str(e)}")
        except Exception as e:
            return Err(f"Ollama Embed Error: {str(e)}")

    def embed_batch(self, texts: list[str]) -> Result[list[list[float]], str]:
        """
        Embed a batch of strings.
        Ollama API unfortunately does not support batch embeddings natively 
        in the `/api/embeddings` endpoint as of v0.1.28 (it takes a single prompt).
        
        We must loop sequentially (O(N)). 
        TODO: Use asyncio for parallelism if throughput becomes a bottleneck.
        """
        if not texts:
            return Err("Empty batch")

        vectors: list[list[float]] = []

        for text in texts:
            res = self.embed(text)
            if isinstance(res, Err):
                # Fail the whole batch if one fails (Atomic)
                return Err(f"Batch failed on item: {res.error}")
            vectors.append(res.value)

        return Ok(vectors)
