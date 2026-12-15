
# evo/adapters/vertex_recognizer.py
from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from .embeddings_vertex import make_embedder
from .query_vectors import find_top_k


@dataclass
class VertexRecognizer:
    project: str
    location: str
    index_endpoint_id: str
    deployed_index_id: str
    model_id: str = "gemini-embedding-001"
    query_task_type: str = "RETRIEVAL_QUERY"
    threshold: float = 0.75  # similarity threshold
    output_dimensionality: Optional[int] = None

    def __post_init__(self):
        self._embed = make_embedder(
            project=self.project,
            location=self.location,
            model_id=self.model_id,
            task_type=self.query_task_type,
            output_dimensionality=self.output_dimensionality,
        )

    def is_recognized_text(self, text: str) -> bool:
        vec = self._embed([text])[0]
        hits = find_top_k(
            project=self.project,
            location=self.location,
            index_endpoint_id=self.index_endpoint_id,
            deployed_index_id=self.deployed_index_id,
            vector=vec,
            k=1,
        )
        if not hits:
            return False
        # Convert Vertex distance to cosine-like similarity if using normalized vectors
        # distance ~ 1 - cosine  (for normalized inner-product/cosine configs)
        dist = hits[0]["distance"]
        sim = 1.0 - dist
        return sim >= self.threshold
