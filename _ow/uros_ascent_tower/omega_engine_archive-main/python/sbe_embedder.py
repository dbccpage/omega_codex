"""
--- yaml
title: sbe_embedder
file_name: sbe_embedder.py
file_location: ~/anomalon/anomalon_kernel/omega_py/sbe_embedder.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: >
  Hilbert Space Mapping -- Sprint 120, STORY-120-003.
  Provides text-to-Hilbert-space embedding with coherence and entropy metrics.
  Uses sentence-transformers (all-MiniLM-L6-v2) when available, falling back
  to MockHilbertMapper for CI and lightweight environments.
---
"""

from __future__ import annotations

import hashlib
import logging
from typing import Any

try:
    import numpy as np

    HAS_NUMPY = True
except ImportError:
    np = None  # type: ignore[assignment]
    HAS_NUMPY = False

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------

MODEL_NAME = "all-MiniLM-L6-v2"
EMBEDDING_DIM = 384


# ---------------------------------------------------------------------------
# Free functions
# ---------------------------------------------------------------------------


def text_to_hilbert(text: str, model: Any = None) -> np.ndarray:
    """Convert *text* to a unit-norm state vector in Hilbert space.

    If *model* is provided it must expose an ``encode(text)`` method
    (sentence-transformers API).  Otherwise a deterministic hash-based
    mock embedding is returned.

    Returns:
        np.ndarray of shape ``(EMBEDDING_DIM,)`` with unit L2 norm.
    """
    if model is not None:
        vec = np.asarray(model.encode(text), dtype=np.float64)
    else:
        # deterministic mock (stable across processes, unlike hash())
        stable_seed = int(hashlib.sha256(text.encode()).hexdigest(), 16) % (2**32)
        rng = np.random.default_rng(seed=stable_seed)
        vec = rng.standard_normal(EMBEDDING_DIM).astype(np.float64)

    norm = np.linalg.norm(vec)
    if norm == 0:
        vec = np.ones(EMBEDDING_DIM, dtype=np.float64) / np.sqrt(EMBEDDING_DIM)
    else:
        vec = vec / norm
    return vec


def compute_coherence(state_vector: np.ndarray) -> float:
    """Compute coherence of a state vector using inner-product norm.

    For a normalised vector the self-inner-product is 1.0, but this
    function also handles un-normalised inputs gracefully.

    Returns:
        float in [0, 1].
    """
    val = float(np.abs(np.dot(state_vector, state_vector)))
    return min(val, 1.0)


def compute_entropy(state_vector: np.ndarray) -> float:
    """Compute Shannon entropy of the probability amplitudes.

    Interprets ``|v_i|^2`` as a probability distribution and computes
    ``H = -sum(p_i * log2(p_i))`` for non-zero bins.

    Returns:
        float >= 0.
    """
    probs = np.abs(state_vector) ** 2
    total = probs.sum()
    if total == 0:
        return 0.0
    probs = probs / total  # normalise to distribution
    probs = probs[probs > 0]
    return float(-np.sum(probs * np.log2(probs)))


# ---------------------------------------------------------------------------
# HilbertMapper class (lazy model loading)
# ---------------------------------------------------------------------------


class HilbertMapper:
    """Wraps a sentence-transformer model with lazy initialisation.

    The model is only loaded on first call to ``embed()``, keeping import
    time fast.  Set ``model_name`` to ``None`` to use the mock embedder.
    """

    MAX_LOAD_ATTEMPTS = 3  # Retry threshold for transient failures

    def __init__(self, model_name: str | None = MODEL_NAME) -> None:
        self._model_name = model_name
        self._model: Any = None
        self._load_attempts = 0
        self._import_failed = False  # Permanent failure: library not installed

    def reset(self) -> None:
        """Reset model state to allow retry after transient failures."""
        self._model = None
        self._load_attempts = 0
        # Note: _import_failed is NOT reset as it's a permanent condition

    def _load_model(self) -> None:
        if self._model is not None:
            return
        if self._model_name is None:
            return  # Mock mode, no model needed
        if self._import_failed:
            return  # Permanent failure, don't retry
        if self._load_attempts >= self.MAX_LOAD_ATTEMPTS:
            return  # Transient failure threshold reached

        self._load_attempts += 1
        try:
            from sentence_transformers import SentenceTransformer  # type: ignore[import-not-found]

            self._model = SentenceTransformer(self._model_name)
            logger.info("Loaded sentence-transformer model: %s", self._model_name)
        except ImportError:
            logger.warning(
                "sentence-transformers not installed; falling back to mock embeddings. "
                "Install with: pip install 'anomalon[sbe]'"
            )
            self._model = None
            self._import_failed = True  # Permanent: library not available
        except Exception:
            logger.warning(
                "Failed to load sentence-transformer model '%s' (attempt %d/%d); "
                "will retry on next call.",
                self._model_name,
                self._load_attempts,
                self.MAX_LOAD_ATTEMPTS,
                exc_info=True,
            )
            self._model = None
            # Transient failure: allow retry

    def embed(self, text: str) -> np.ndarray:
        """Embed *text* to a unit-norm Hilbert-space vector."""
        self._load_model()
        return text_to_hilbert(text, model=self._model)

    def compute_coherence(self, state_vector: np.ndarray) -> float:
        """Coherence in [0, 1]."""
        return compute_coherence(state_vector)

    def compute_entropy(self, state_vector: np.ndarray) -> float:
        """Shannon entropy >= 0."""
        return compute_entropy(state_vector)


class MockHilbertMapper(HilbertMapper):
    """Mock mapper that never loads a real model.

    Used in CI and tests where sentence-transformers is unavailable.
    Returns deterministic embeddings based on text hash.
    """

    def __init__(self) -> None:
        super().__init__(model_name=None)
