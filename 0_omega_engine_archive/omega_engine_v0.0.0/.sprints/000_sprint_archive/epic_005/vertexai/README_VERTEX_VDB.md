
# Vertex AI Vector Search adapter (for UROS R-tier)

This folder contains adapters that let the **UROSHooks.is_recognized** call Google Cloud **Vertex AI Vector Search**:

- `embeddings_vertex.py` – wraps Vertex AI **Text Embeddings API** (e.g., `gemini-embedding-001`).
- `query_vectors.py` – queries a deployed **Vector Search Index Endpoint** via `MatchServiceClient.find_neighbors`.
- `vertex_recognizer.py` – glues embeddings + query into a simple `is_recognized_text()` check with a similarity threshold.

**Docs:**
- Manage Vector Search indexes and parameters (dimensions, distance, shards, batch vs. stream):
  https://docs.cloud.google.com/vertex-ai/docs/vector-search/create-manage-index
- Quickstart / notebooks to create + deploy + query an index:
  https://docs.cloud.google.com/vertex-ai/docs/vector-search/quickstart
- Text Embeddings API (task_type, dimensions, limits):
  https://docs.cloud.google.com/vertex-ai/generative-ai/docs/model-reference/text-embeddings-api
  https://docs.cloud.google.com/vertex-ai/generative-ai/docs/embeddings/get-text-embeddings
- Upserts for STREAM_UPDATE indices (Python): `IndexServiceClient.UpsertDatapoints`.
  https://docs.cloud.google.com/python/docs/reference/aiplatform/latest/google.cloud.aiplatform_v1.types.UpsertDatapointsRequest
