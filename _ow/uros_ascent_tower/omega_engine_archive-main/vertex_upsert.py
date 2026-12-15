#!/usr/bin/env python3
"""
vertex_upsert.py — Upsert datapoints into a Vertex AI Vector Search (STREAM_UPDATE) index.

This script reads JSONL records and upserts vectors into an existing Vertex AI
Vector Search index. Each line can contain either a precomputed vector or text
that will be embedded on-the-fly using the Vertex AI Text Embeddings API.

JSONL line schema (any of the following):
  {"id": "ITEM_ID", "vector": [0.1, 0.2, ...]}
  {"id": "ITEM_ID", "text": "Document or pattern description..."}
  {"id": "ITEM_ID", "text": "...", "namespace": "ns", "allow": ["tag1","tag2"]}

Notes
- The index must be created with dimensions matching your embedding model if you
  plan to embed text on-the-fly (e.g., 3072 for gemini-embedding-001, or 768 for
  text-embedding-005). Distance measure should be DOT_PRODUCT or COSINE.
- Use STREAM_UPDATE to enable online upserts via IndexService.UpsertDatapoints.

References
- Vertex AI Vector Search: create/manage indexes (batch vs stream, dimensions,
  distance): https://docs.cloud.google.com/vertex-ai/docs/vector-search/create-manage-index
- Python: UpsertDatapointsRequest & IndexServiceClient.UpsertDatapoints:
  https://docs.cloud.google.com/python/docs/reference/aiplatform/latest/google.cloud.aiplatform_v1.types.UpsertDatapointsRequest
- Text Embeddings API (task_type, dimensions, limits):
  https://docs.cloud.google.com/vertex-ai/generative-ai/docs/embeddings/get-text-embeddings

Example
  python vertex_upsert.py     --project my-proj --location us-central1     --index-id 1234567890123456789     --input patterns.jsonl     --embed-model gemini-embedding-001 --embed-task RETRIEVAL_DOCUMENT     --batch-size 256

"""
from __future__ import annotations

import argparse
import json
import sys
from typing import Any, Dict, Iterable, List, Optional

# Vertex AI Text Embeddings API (via vertexai SDK)
import vertexai

# Vertex AI Vector Search (low-level v1 client)
from google.cloud import aiplatform_v1 as aipv1
from vertexai import generative_models


def _read_jsonl(paths: List[str]) -> Iterable[Dict[str, Any]]:
    for p in paths:
        if p == "-":
            for line in sys.stdin:
                s = line.strip()
                if not s: continue
                yield json.loads(s)
            continue
        with open(p, 'r', encoding='utf-8') as f:
            for line in f:
                s = line.strip()
                if not s: continue
                yield json.loads(s)


def _chunks(xs: List[Any], n: int) -> Iterable[List[Any]]:
    for i in range(0, len(xs), n):
        yield xs[i:i+n]


def _normalize(vec: List[float]) -> List[float]:
    # Normalize to unit length (safe for DOT_PRODUCT/COSINE indexes)
    import math
    n = math.sqrt(sum(v*v for v in vec)) + 1e-9
    return [v / n for v in vec]


def _make_embedder(project: str, location: str, model_id: str, task_type: str,
                   output_dimensionality: Optional[int]) -> Any:
    vertexai.init(project=project, location=location)
    model = generative_models.EmbeddingModel.from_pretrained(model_id)
    def embed(texts: List[str]) -> List[List[float]]:
        resp = model.get_embeddings(
            contents=texts,
            task_type=task_type,
            output_dimensionality=output_dimensionality,
        )
        return [e.values for e in resp]
    return embed


def resolve_index_name(project: str, location: str, index: str) -> str:
    # Accept either a raw ID or a full resource name
    if index.startswith("projects/"):
        return index
    return f"projects/{project}/locations/{location}/indexes/{index}"


def upsert(
    project: str,
    location: str,
    index_name: str,
    items: Iterable[Dict[str, Any]],
    embedder: Optional[Any],
    batch_size: int = 256,
    normalize: bool = False,
) -> int:
    client = aipv1.IndexServiceClient(
        client_options={"api_endpoint": f"{location}-aiplatform.googleapis.com"}
    )

    # Preload into memory to batch; for very large streams you could stream-batch
    # but here we favor simplicity.
    records = list(items)

    # Prepare datapoints
    dps: List[aipv1.IndexDatapoint] = []

    # First, embed any text-only items in mini-batches (reuse batch_size)
    text_buf: List[str] = []
    text_idx: List[int] = []
    for i, r in enumerate(records):
        if 'vector' in r and isinstance(r['vector'], list):
            vec = r['vector']
            if normalize:
                vec = _normalize(vec)
            dps.append(aipv1.IndexDatapoint(
                datapoint_id=str(r['id']),
                feature_vector=vec,
            ))
        elif 'text' in r and embedder is not None:
            text_buf.append(r['text'])
            text_idx.append(i)
            if len(text_buf) >= batch_size:
                _flush_embeds(text_buf, text_idx, records, dps, embedder, normalize)
                text_buf, text_idx = [], []
        else:
            raise ValueError(f"Record {i} missing 'vector' or 'text': {r}")

    if text_buf:
        _flush_embeds(text_buf, text_idx, records, dps, embedder, normalize)

    # Optional: add restricts if provided per record (namespace/allow)
    # If you want per-item restricts: re-walk and attach; here we keep minimal.

    # Upsert in batches
    total = 0
    for chunk in _chunks(dps, batch_size):
        req = aipv1.UpsertDatapointsRequest(index=index_name, datapoints=chunk)
        client.upsert_datapoints(request=req)  # returns Empty
        total += len(chunk)
    return total


def _flush_embeds(texts: List[str], idxs: List[int], records: List[Dict[str,Any]],
                  dps: List[aipv1.IndexDatapoint], embedder: Any, normalize: bool) -> None:
    vectors = embedder(texts)
    if len(vectors) != len(idxs):
        raise RuntimeError("Embedding count mismatch")
    for vec, rec_i in zip(vectors, idxs):
        if normalize:
            vec = _normalize(vec)
        r = records[rec_i]
        dps.append(aipv1.IndexDatapoint(
            datapoint_id=str(r['id']),
            feature_vector=vec,
        ))


def main():
    ap = argparse.ArgumentParser(description="Upsert datapoints into a Vertex AI Vector Search STREAM_UPDATE index")
    ap.add_argument('--project', required=True)
    ap.add_argument('--location', required=True, help='Vertex region, e.g., us-central1')
    ap.add_argument('--index-id', required=True, help='Index ID or full resource name')
    ap.add_argument('--input', nargs='+', required=True, help='One or more JSONL files; use - for stdin')
    ap.add_argument('--batch-size', type=int, default=256)
    ap.add_argument('--normalize', action='store_true', help='L2-normalize vectors before upsert')

    # Embedding options for text lines
    ap.add_argument('--embed-model', default='gemini-embedding-001')
    ap.add_argument('--embed-task', default='RETRIEVAL_DOCUMENT', help='Task type for embeddings (doc side)')
    ap.add_argument('--embed-dim', type=int, default=None, help='Optional output dimensionality')

    args = ap.parse_args()

    index_name = resolve_index_name(args.project, args.location, args.index_id)

    # Decide if we need an embedder
    need_embed = False
    # Peek first few lines to check for 'text' fields
    # (We must still stream full input; so read all then decide.)
    items = list(_read_jsonl(args.input))
    for r in items[:50]:
        if 'text' in r and 'vector' not in r:
            need_embed = True; break

    embedder = None
    if need_embed:
        embedder = _make_embedder(
            project=args.project,
            location=args.location,
            model_id=args.embed_model,
            task_type=args.embed_task,
            output_dimensionality=args.embed_dim,
        )

    total = upsert(
        project=args.project,
        location=args.location,
        index_name=index_name,
        items=items,
        embedder=embedder,
        batch_size=args.batch_size,
        normalize=args.normalize,
    )
    print(f"Upserted {total} datapoints into {index_name}")


if __name__ == '__main__':
    main()
