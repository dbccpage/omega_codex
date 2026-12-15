
# evo/adapters/embeddings_vertex.py
from __future__ import annotations

from typing import List, Optional

# Vertex AI SDKs
try:
    import vertexai
    from vertexai import generative_models
except Exception:
    vertexai = None
    generative_models = None


def make_embedder(
    project: str,
    location: str,
    model_id: str = "gemini-embedding-001",
    task_type: str = "RETRIEVAL_QUERY",
    output_dimensionality: Optional[int] = None,
):
    """Returns a callable embed(texts: List[str]) -> List[List[float]] using Vertex AI.
    Requires: `pip install google-cloud-aiplatform` (which provides `vertexai`).
    Docs: Text Embeddings API (task_type, dimensions):
      - https://docs.cloud.google.com/vertex-ai/generative-ai/docs/model-reference/text-embeddings-api
      - https://docs.cloud.google.com/vertex-ai/generative-ai/docs/embeddings/get-text-embeddings
    """
    if vertexai is None or generative_models is None:
        raise RuntimeError("Vertex AI SDK not available. Install google-cloud-aiplatform and retry.")

    vertexai.init(project=project, location=location)
    model = generative_models.EmbeddingModel.from_pretrained(model_id)

    def embed(texts: List[str]) -> List[List[float]]:
        # The SDK returns a list of embedding objects with `.values` floats
        resp = model.get_embeddings(
            contents=texts,
            task_type=task_type,
            # output_dimensionality is optional; can reduce vector size/cost
            output_dimensionality=output_dimensionality,
        )
        return [e.values for e in resp]

    return embed
