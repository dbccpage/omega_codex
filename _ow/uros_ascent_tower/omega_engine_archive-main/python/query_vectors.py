
# evo/adapters/query_vectors.py
from __future__ import annotations

from typing import Any, Dict

import numpy as np
from google.cloud import aiplatform_v1

# Docs:
# - Vector Search quickstart & SDK patterns for endpoints and queries
#   https://docs.cloud.google.com/vertex-ai/docs/vector-search/quickstart
# - MatchService.find_neighbors


def _normalize(vec):
    v = np.asarray(vec, dtype='float32')
    n = float(np.linalg.norm(v) + 1e-9)
    return (v / n).astype('float32').tolist()


def find_top_k(
    project: str,
    location: str,
    index_endpoint_id: str,
    deployed_index_id: str,
    vector: list[float],
    k: int = 1,
) -> list[Dict[str, Any]]:
    client = aiplatform_v1.MatchServiceClient(
        client_options={"api_endpoint": f"{location}-aiplatform.googleapis.com"}
    )
    req = aiplatform_v1.FindNeighborsRequest(
        index_endpoint=f"projects/{project}/locations/{location}/indexEndpoints/{index_endpoint_id}",
        deployed_index_id=deployed_index_id,
        queries=[aiplatform_v1.FindNeighborsRequest.Query(
            neighbor_count=k,
            datapoint=aiplatform_v1.IndexDatapoint(
                datapoint_id="probe",
                feature_vector=_normalize(vector),
            ),
        )],
    )
    resp = client.find_neighbors(request=req)
    out = []
    if not resp.nearest_neighbors:
        return out
    for neigh in resp.nearest_neighbors[0].neighbors:
        out.append({
            "id": neigh.datapoint.datapoint_id,
            "distance": float(neigh.distance),
            "datapoint": neigh.datapoint,
        })
    return out
