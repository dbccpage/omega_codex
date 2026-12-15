"""
--- yaml
title: memory_bridge
file_name: memory_bridge.py
file_location: ~/anomalon/anomalon_kernel/application/services/memory_bridge.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from __future__ import annotations

"""
--- yaml
title: memory_bridge
file_name: memory_bridge.py
file_location: ~/anomalon/anomalon_kernel/engines/
status: Diamond
invariance_level: Tier 11 (Memory)
logic_system: Vector Space / Cosine Similarity
substrate: Python / Ollama
---
"""

"""
The Sovereign Memory Bridge (UROS-2 Territory / UROS-6 Synthesis).

Connects the Diamond Press -> Event Spine -> Vector Store -> UMI.
Enables the UROS R-Tier: "Recognized" problems skip the Diamond Press entirely.

"The Anomalon does not forget. If it has solved this before, the answer
is already written in the Vector Space."

Architecture:
    Embedder (Ollama) -> VectorIndex (Local File) -> Similarity Query
    Diamond Press -> commit_lambda() -> embed + upsert -> VectorIndex
    Omphalos -> is_recognized() -> query -> O(1) if match

Constraints:
    - Zero Cloud Dependency (Ollama only).
    - Lookup < 20ms (cosine similarity on numpy arrays).
    - All morphisms in Kleisli(Result).
"""

import hashlib
import json
import logging
import math
import time
from dataclasses import asdict, dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from anomalon_kernel.domain.primitives.result import Err, Ok, Result

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# Configuration
# ---------------------------------------------------------------------------

# Calibration notes (2026-02-15):
#
#   Model: nomic-embed-text (768d) — more discriminating
#     Exact match:       1.0000
#     Close paraphrase:  0.70-0.78
#     Unrelated:         0.37-0.40
#     Recommended threshold: 0.75
#
#   Model: qwen2.5:0.5b (896d) — broader similarity
#     Exact match:       1.0000
#     Close paraphrase:  0.88-0.94
#     Unrelated:         < 0.73
#     Recommended threshold: 0.92
#
# Per-model thresholds applied in SovereignEmbedder.
SIMILARITY_THRESHOLDS = {
    "nomic-embed-text": 0.75,
    "qwen2.5:0.5b": 0.92,
}
SIMILARITY_THRESHOLD = 0.80  # Default fallback (conservative)
INDEX_PATH = Path(".intelligence/.knowledge/vector_index.json")
EMBEDDING_MODEL = "nomic-embed-text"  # Preferred sovereign model (768d)
FALLBACK_MODEL = "qwen2.5:0.5b"  # Available fallback (896d)


# ---------------------------------------------------------------------------
# Pure Math: Cosine Similarity (No Dependencies)
# ---------------------------------------------------------------------------

def cosine_similarity(a: List[float], b: List[float]) -> float:
    """
    Compute cosine similarity between two vectors.

    Pure function. No side effects. O(N) where N = dimension.

    Returns value in [-1, 1]. Higher = more similar.
    """
    if len(a) != len(b) or len(a) == 0:
        return 0.0

    dot = sum(x * y for x, y in zip(a, b))
    norm_a = math.sqrt(sum(x * x for x in a))
    norm_b = math.sqrt(sum(x * x for x in b))

    if norm_a == 0.0 or norm_b == 0.0:
        return 0.0

    return dot / (norm_a * norm_b)


# ---------------------------------------------------------------------------
# Vector Memory Entry
# ---------------------------------------------------------------------------

@dataclass
class MemoryEntry:
    """A single entry in the Sovereign Vector Index."""
    id: str
    intent_text: str
    intent_hash: str
    embedding: List[float]
    lambda_path: str
    created_at: str
    touch_count: int = 0
    metadata: Dict[str, Any] = field(default_factory=dict)


# ---------------------------------------------------------------------------
# The Sovereign Vector Index (Local, File-Based)
# ---------------------------------------------------------------------------

class SovereignVectorIndex:
    """
    Local file-based vector index.

    Stores embeddings alongside their metadata in a JSON file.
    Provides O(N) brute-force nearest-neighbor search.
    For N < 10,000 entries, this completes in < 20ms on modern hardware.

    Anti-Bullshit: The index is the file. If the file doesn't exist,
    the memory is empty. No hidden state.
    """

    def __init__(self, index_path: Path = INDEX_PATH):
        self.index_path = index_path
        self._entries: Dict[str, MemoryEntry] = {}
        self._load()

    def _load(self):
        """Load index from disk."""
        if self.index_path.exists():
            try:
                with open(self.index_path, "r", encoding="utf-8") as f:
                    data = json.load(f)
                for key, val in data.items():
                    self._entries[key] = MemoryEntry(
                        id=val["id"],
                        intent_text=val["intent_text"],
                        intent_hash=val["intent_hash"],
                        embedding=val["embedding"],
                        lambda_path=val["lambda_path"],
                        created_at=val["created_at"],
                        touch_count=val.get("touch_count", 0),
                        metadata=val.get("metadata", {}),
                    )
                logger.info(
                    f"SovereignVectorIndex: Loaded {len(self._entries)} entries "
                    f"from {self.index_path}"
                )
            except Exception as e:
                logger.warning(f"VectorIndex load failed: {e}. Starting fresh.")

    def _persist(self):
        """Write index to disk (Side-Effect = Truth)."""
        self.index_path.parent.mkdir(parents=True, exist_ok=True)
        data = {}
        for key, entry in self._entries.items():
            data[key] = asdict(entry)
        with open(self.index_path, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2)

    def upsert(self, entry: MemoryEntry):
        """Insert or update an entry."""
        self._entries[entry.id] = entry
        self._persist()

    def query_similar(
        self,
        query_vector: List[float],
        top_k: int = 3,
        threshold: float = SIMILARITY_THRESHOLD,
    ) -> List[Tuple[MemoryEntry, float]]:
        """
        Find the most similar entries to the query vector.

        Returns list of (entry, similarity_score) tuples,
        sorted by similarity descending. Only entries above threshold.

        O(N * D) where N = entries, D = dimension.
        For N=10000, D=768: ~7.6M ops. < 20ms on modern CPU.
        """
        if not self._entries or not query_vector:
            return []

        results: List[Tuple[MemoryEntry, float]] = []

        for entry in self._entries.values():
            sim = cosine_similarity(query_vector, entry.embedding)
            if sim >= threshold:
                entry.touch_count += 1
                results.append((entry, sim))

        # Sort by similarity descending
        results.sort(key=lambda x: x[1], reverse=True)

        if results:
            self._persist()  # Save updated touch counts

        return results[:top_k]

    @property
    def size(self) -> int:
        return len(self._entries)


# ---------------------------------------------------------------------------
# The Sovereign Embedder (Ollama Bridge)
# ---------------------------------------------------------------------------

class SovereignEmbedder:
    """
    Wraps LocalOllamaEmbedder with graceful degradation.

    Tries nomic-embed-text first, falls back to qwen2.5:0.5b.
    If Ollama is offline, returns Err (never crashes).
    """

    def __init__(self, model: str = EMBEDDING_MODEL):
        self._model = model
        self._base_url = "http://localhost:11434"
        self._dimension: Optional[int] = None

    @property
    def active_model(self) -> str:
        """The model currently in use (may differ from init if fallback occurred)."""
        return self._model

    @property
    def recommended_threshold(self) -> float:
        """Model-calibrated similarity threshold."""
        return SIMILARITY_THRESHOLDS.get(self._model, SIMILARITY_THRESHOLD)

    def embed(self, text: str) -> Result[List[float], str]:
        """Embed text via Ollama. Returns Result[vector, error]."""
        if not text or not text.strip():
            return Err("Empty text cannot be embedded.")

        try:
            import requests
            url = f"{self._base_url}/api/embeddings"
            payload = {"model": self._model, "prompt": text}

            response = requests.post(url, json=payload, timeout=10)

            if response.status_code != 200:
                # Try fallback model
                if self._model != FALLBACK_MODEL:
                    logger.warning(
                        f"Model {self._model} failed. Trying {FALLBACK_MODEL}..."
                    )
                    payload["model"] = FALLBACK_MODEL
                    response = requests.post(url, json=payload, timeout=10)
                    if response.status_code != 200:
                        return Err(
                            f"Ollama API Error {response.status_code}: "
                            f"{response.text[:100]}"
                        )
                    self._model = FALLBACK_MODEL
                else:
                    return Err(
                        f"Ollama API Error {response.status_code}: "
                        f"{response.text[:100]}"
                    )

            data = response.json()
            embedding = data.get("embedding")

            if not embedding:
                return Err("Ollama response missing 'embedding' field.")

            self._dimension = len(embedding)
            return Ok(embedding)

        except Exception as e:
            return Err(f"Embedding failed: {e}")


# ---------------------------------------------------------------------------
# The Memory Bridge (The Main Engine)
# ---------------------------------------------------------------------------

class MemoryBridge:
    """
    The Sovereign Memory Bridge.

    Connects:
    - Diamond Press (output) -> Vector Index (storage)
    - Omphalos (input) -> Vector Index (recognition)

    Methods:
    - commit_lambda(): Called after Diamond Press crystallizes. Embeds + upserts.
    - is_recognized(): Called before Diamond Press. Checks for semantic match.
    """

    def __init__(
        self,
        embedder: Optional[SovereignEmbedder] = None,
        index: Optional[SovereignVectorIndex] = None,
    ):
        self.embedder = embedder or SovereignEmbedder()
        self.index = index or SovereignVectorIndex()

    # ------------------------------------------------------------------
    # Upsert Path (Diamond Press -> Vector Index)
    # ------------------------------------------------------------------

    def commit_lambda(
        self,
        intent_text: str,
        lambda_path: str,
        code: str = "",
        metadata: Optional[Dict[str, Any]] = None,
    ) -> Result[MemoryEntry, str]:
        """
        Vectorize and store a Hardened Lambda.

        Called after the Diamond Press crystallizes a solution.
        This is the "write" side of the bridge.

        Morphism: (Intent, Path) -> Result[MemoryEntry, str]
        """
        # 1. Embed the intent (ONLY the intent text, not code)
        # Symmetry: is_recognized() embeds the same way.
        # Code is stored in metadata, not in the embedding vector.
        embed_result = self.embedder.embed(intent_text)

        if embed_result.is_err:
            return Err(f"Vectorization failed: {embed_result.unwrap_err()}")

        embedding = embed_result.unwrap()

        # 2. Create entry
        intent_hash = hashlib.sha256(
            " ".join(intent_text.strip().lower().split()).encode("utf-8")
        ).hexdigest()

        entry = MemoryEntry(
            id=intent_hash,
            intent_text=intent_text,
            intent_hash=intent_hash,
            embedding=embedding,
            lambda_path=lambda_path,
            created_at=datetime.now().isoformat(),
            metadata=metadata or {},
        )

        # 3. Upsert to index (Side-Effect = Truth)
        self.index.upsert(entry)

        logger.info(
            f"MemoryBridge: Committed {intent_hash[:12]}... -> {lambda_path} "
            f"(dim={len(embedding)})"
        )

        return Ok(entry)

    # ------------------------------------------------------------------
    # Recognition Path (Omphalos -> Vector Index)
    # ------------------------------------------------------------------

    def is_recognized(
        self,
        intent_text: str,
        threshold: Optional[float] = None,
    ) -> Result[Tuple[MemoryEntry, float], str]:
        """
        Check if this intent has been solved before.

        UROS R-Tier Activation:
        - Embed the new intent.
        - Query the vector index for semantic matches.
        - If similarity > threshold: RECOGNIZED. Return the existing lambda.
        - Else: UNIQUE. Must spawn Diamond Press.

        Morphism: Intent -> Result[(MemoryEntry, similarity), str]

        Latency target: < 20ms (embed) + < 5ms (search) = < 25ms total.
        """
        # Use model-calibrated threshold if none provided
        if threshold is None:
            threshold = getattr(
                self.embedder, 'recommended_threshold', SIMILARITY_THRESHOLD
            )

        t0 = time.perf_counter()

        # 1. Embed the query
        embed_result = self.embedder.embed(intent_text)
        if embed_result.is_err:
            return Err(f"Recognition embed failed: {embed_result.unwrap_err()}")

        query_vector = embed_result.unwrap()

        # 2. Search the index
        matches = self.index.query_similar(
            query_vector, top_k=1, threshold=threshold
        )

        elapsed_ms = (time.perf_counter() - t0) * 1000

        if matches:
            entry, similarity = matches[0]
            logger.info(
                f"MemoryBridge: RECOGNIZED intent (sim={similarity:.4f}, "
                f"latency={elapsed_ms:.1f}ms) -> {entry.lambda_path}"
            )
            return Ok((entry, similarity))
        else:
            logger.debug(
                f"MemoryBridge: UNIQUE intent (no match above {threshold}, "
                f"latency={elapsed_ms:.1f}ms). Index size: {self.index.size}"
            )
            return Err(
                f"Intent not recognized (threshold={threshold}, "
                f"index_size={self.index.size})"
            )


# ---------------------------------------------------------------------------
# Singleton Instances
# ---------------------------------------------------------------------------

EMBEDDER = SovereignEmbedder()
VECTOR_INDEX = SovereignVectorIndex()
MEMORY_BRIDGE = MemoryBridge(embedder=EMBEDDER, index=VECTOR_INDEX)
