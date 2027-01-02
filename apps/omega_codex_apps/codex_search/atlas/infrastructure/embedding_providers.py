"""Infrastructure embedding providers implementing EmbeddingProviderPort (384-d)."""

from __future__ import annotations

import math
from typing import Any

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result


def _validate_vector(raw_vec: Any, expected_dim: int) -> list[float]:
    vec = [float(x) for x in raw_vec]
    if len(vec) != expected_dim:
        raise ValueError(f"Expected {expected_dim}-d vector, got {len(vec)}")
    if not all(math.isfinite(x) for x in vec):
        raise ValueError("Embedding vector contains non-finite float values")
    return vec


class FastEmbedProvider:
    """Local 384-d CPU embedding provider backed by `fastembed` (`BAAI/bge-small-en-v1.5`)."""

    def __init__(
        self,
        model_name: str = "BAAI/bge-small-en-v1.5",
        dimensions: int = 384,
        batch_size: int = 128,
    ) -> None:
        self._model_name = model_name
        self._dimensions = dimensions
        self._batch_size = batch_size
        self._model: Any = None

    @property
    def model_name(self) -> str:
        return self._model_name

    @property
    def dimensions(self) -> int:
        return self._dimensions

    def embed_texts(self, texts: list[str]) -> Result[list[list[float]], Refusal]:
        if not texts:
            return Ok([])
        try:
            if self._model is None:
                from fastembed import TextEmbedding

                self._model = TextEmbedding(model_name=self._model_name)
            vectors: list[list[float]] = []
            for start in range(0, len(texts), self._batch_size):
                batch = texts[start : start + self._batch_size]
                for emb in self._model.embed(batch, batch_size=self._batch_size):
                    vectors.append(_validate_vector(emb, self._dimensions))
            return Ok(vectors)
        except (ImportError, OSError, RuntimeError, ValueError, TypeError) as exc:
            return Err(
                Refusal(
                    AtlasErrorCode.EXTERNAL_TOOL_FAILED,
                    f"FastEmbed ({self._model_name}) failed: {exc}",
                )
            )


class OpenAIEmbeddingProvider:
    """OpenAI embeddings provider configured for 384-d vectors (`text-embedding-3-small`)."""

    def __init__(
        self,
        api_key: str,
        model_name: str = "text-embedding-3-small",
        dimensions: int = 384,
        batch_size: int = 256,
    ) -> None:
        self._api_key = api_key.strip()
        self._model_name = model_name
        self._dimensions = dimensions
        self._batch_size = batch_size

    @property
    def model_name(self) -> str:
        return self._model_name

    @property
    def dimensions(self) -> int:
        return self._dimensions

    def embed_texts(self, texts: list[str]) -> Result[list[list[float]], Refusal]:
        if not texts:
            return Ok([])
        if not self._api_key:
            return Err(
                Refusal(
                    AtlasErrorCode.EXTERNAL_TOOL_FAILED,
                    "OPENAI_API_KEY is required when using --embedding-provider openai",
                )
            )
        try:
            from openai import OpenAI, OpenAIError
        except ImportError as exc:
            return Err(
                Refusal(
                    AtlasErrorCode.EXTERNAL_TOOL_FAILED,
                    f"openai package is required for --embedding-provider openai: {exc}",
                )
            )
        try:
            client = OpenAI(api_key=self._api_key, max_retries=5, timeout=120.0)
            vectors: list[list[float]] = []
            for start in range(0, len(texts), self._batch_size):
                batch = texts[start : start + self._batch_size]
                resp = client.embeddings.create(
                    model=self._model_name,
                    input=batch,
                    dimensions=self._dimensions,
                )
                ordered = sorted(resp.data, key=lambda item: int(item.index))
                for item in ordered:
                    vectors.append(_validate_vector(item.embedding, self._dimensions))
            return Ok(vectors)
        except (OpenAIError, OSError, RuntimeError, ValueError, TypeError) as exc:
            return Err(
                Refusal(
                    AtlasErrorCode.EXTERNAL_TOOL_FAILED,
                    f"OpenAI embeddings ({self._model_name}) failed: {exc}",
                )
            )
