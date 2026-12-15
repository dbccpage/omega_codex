Absolutely—let’s refit your Vector DB layer around **Vertex AI Vector Search** (formerly Matching Engine) and the **Vertex AI Text Embeddings API** so your UROS “R (Recognized)” tier runs natively in GCP.

Below is an end‑to‑end design you can drop into your existing `evo/` scaffold:

*   **What you’ll use** (managed GCP services + models)
*   **How to ingest** your existing **JSONL** files (batch vs. streaming/upsert)
*   **How to query** the index from Python for recognition
*   **How to wire it** into `UROSHooks.is_recognized`
*   **How to run** via `run_evo.py --vdb vertex:...`

I’ll cite Google’s current docs and samples along the way.

***

## 1) The GCP-native shape

**Services & models**

*   **Vertex AI Vector Search**: managed ANN vector database with **indexes** and **index endpoints**. You can choose **BATCH\_UPDATE** or **STREAM\_UPDATE** depending on whether you rebuild in bulk or upsert datapoints incrementally. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/docs/vector-search/create-manage-index), [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/docs/vector-search/quickstart)
*   **Vertex AI Text Embeddings API**: use **`gemini-embedding-001`** (up to 3072 dims) or smaller models like **`text-embedding-005`** (768 dims) depending on quality/cost. (You can also set `task_type` to improve retrieval quality.) [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/model-reference/text-embeddings-api), [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/embeddings/get-text-embeddings)

> If you plan to connect Vector Search into Vertex **RAG Engine**, ensure the index uses **STREAM\_UPDATE** and a supported **distance measure** (dot product or cosine) and that its **dimension** matches your embedding model. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/rag-engine/use-vertexai-vector-search)

***

## 2) Ingesting your JSONL files (you have five already)

Vertex AI Vector Search supports two ingestion patterns:

### A) **Batch** indices (periodic rebuilds)

*   Store vectors in **GCS** (e.g., folder with **JSONL** shards) and create the index with an **`index_metadata.json`** pointing to your bucket (`contentsDeltaUri`). Then **create** and **deploy** the index to an **index endpoint**. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/docs/vector-search/create-manage-index)

This is best when you re-index on a cadence (daily/weekly) and don’t need online upserts.

### B) **Streaming** indices (upsert online)

*   Create index with **`STREAM_UPDATE`** and use the **IndexServiceClient.UpsertDatapoints** method to add or update vectors without rebuilding. There’s a first‑class **UpsertDatapointsRequest** in `google.cloud.aiplatform_v1`. There’s also a `gcloud ai indexes upsert-datapoints` for CLI flows. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/python/docs/reference/aiplatform/latest/google.cloud.aiplatform_v1.services.index_service.IndexServiceClient), [\[docs.cloud...google.com\]](https://docs.cloud.google.com/python/docs/reference/aiplatform/latest/google.cloud.aiplatform_v1.types.UpsertDatapointsRequest), [\[docs.cloud...google.com\]](https://docs.cloud.google.com/sdk/gcloud/reference/ai/indexes/upsert-datapoints)

> If your five JSONL files were already sent to the database via the console or batch build, you can **keep batch** and later **switch to STREAM\_UPDATE** for fast incremental evolution. (Both flows are supported; the choice is about operational style.) [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/docs/vector-search/create-manage-index)

***

## 3) Create / deploy the index (one‑time setup)

### Using Python SDK (high-level path + notes)

> Google’s quickstart + samples show end‑to‑end: create index, endpoint, deploy; it takes minutes for small demos and can take longer for large shards. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/docs/vector-search/quickstart), [\[github.com\]](https://github.com/GoogleCloudPlatform/vertex-ai-samples/blob/main/notebooks/official/vector_search/sdk_vector_search_for_indexing.ipynb)

**Key parameters** (set in index metadata):

*   `dimensions`: **must match** your embedding model (e.g., 3072 for `gemini-embedding-001`, or 768 for `text-embedding-005`). [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/model-reference/text-embeddings-api)
*   `distanceMeasureType`: `DOT_PRODUCT_DISTANCE` or `COSINE_DISTANCE`. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/rag-engine/use-vertexai-vector-search)
*   `index_update_method`: `BATCH_UPDATE` **or** `STREAM_UPDATE`. [\[developers...maindex.ai\]](https://developers.llamaindex.ai/python/framework/integrations/vector_stores/vertexaivectorsearchdemo/)
*   `shardSize`, algorithm config (`treeAhConfig`) for perf/cost. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/docs/vector-search/create-manage-index)

***

## 4) Embeddings on Vertex AI (documents & queries)

Use **Text Embeddings API**. Recommended defaults:

*   **Model**: `gemini-embedding-001` for strongest performance across English, multilingual, and **code** (it supersedes the older specialized models) [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/model-reference/text-embeddings-api)
*   **task\_type**: use `RETRIEVAL_DOCUMENT` for adding patterns/doc side; use `RETRIEVAL_QUERY` for incoming query text / rule strings. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/model-reference/text-embeddings-api), [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/embeddings/get-text-embeddings)

> Docs have up‑to‑date limits and request schema; you can also lower `outputDimensionality` to trade memory for speed. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/embeddings/get-text-embeddings)

***

## 5) Python snippets (drop‑in)

Below are **focused** snippets to (a) upsert your vectors, (b) query top‑k, and (c) plug into `UROSHooks`.

> Assumes `pip install google-cloud-aiplatform>=1.35.0` (or latest) and your service account has Vertex AI perms. [\[pypi.org\]](https://pypi.org/project/google-cloud-aiplatform/)

### 5.1 Upsert (STREAM\_UPDATE indices)

```python
# upsert_vectors.py
from google.cloud import aiplatform_v1 as aiplatform_v1
from google.cloud.aiplatform_v1.types import IndexDatapoint, UpsertDatapointsRequest

PROJECT = "your-project"
LOCATION = "us-central1"
INDEX_ID = "your-index-id"
INDEX_NAME = f"projects/{PROJECT}/locations/{LOCATION}/indexes/{INDEX_ID}"

def upsert_datapoints(items):
    """
    items: iterable of dicts like:
      {"id": "SQLI_42", "vector": [float,...], "namespace": "security", "restricts": [{"namespace":"cat","allowList":["sec"]}]}
    """
    client = aiplatform_v1.IndexServiceClient(client_options={"api_endpoint": f"{LOCATION}-aiplatform.googleapis.com"})
    dps = []
    for it in items:
        dps.append(IndexDatapoint(
            datapoint_id = it["id"],
            feature_vector = it["vector"],
            # Optional: restricts / numeric_restricts / crowding_tag / neighbors_metadata etc.
            # restricts = [IndexDatapoint.Restriction(namespace="cat", allow_list=["sec"])]
        ))
    req = UpsertDatapointsRequest(index=INDEX_NAME, datapoints=dps)
    client.upsert_datapoints(request=req)   # returns Empty
    print(f"Upserted {len(dps)} datapoints into {INDEX_NAME}")
```

*   The public Python reference for **`UpsertDatapointsRequest`** and **`IndexServiceClient`** is here; it documents the message and client methods. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/python/docs/reference/aiplatform/latest/google.cloud.aiplatform_v1.types.UpsertDatapointsRequest), [\[docs.cloud...google.com\]](https://docs.cloud.google.com/python/docs/reference/aiplatform/latest/google.cloud.aiplatform_v1.services.index_service.IndexServiceClient)
*   You can also use CLI: `gcloud ai indexes upsert-datapoints ...` [\[docs.cloud...google.com\]](https://docs.cloud.google.com/sdk/gcloud/reference/ai/indexes/upsert-datapoints)

### 5.2 Query (online nearest neighbors)

```python
# query_vectors.py
from google.cloud import aiplatform_v1 as aiplatform_v1
from google.cloud.aiplatform_v1.types import FindNeighborsRequest
import numpy as np

PROJECT = "your-project"
LOCATION = "us-central1"
INDEX_ENDPOINT = "your-index-endpoint-id"   # deployed endpoint
DEPLOYED_INDEX_ID = "your-deployed-index-id"

def normalize(vec):
    v = np.asarray(vec, dtype="float32")
    n = np.linalg.norm(v) + 1e-9
    return (v / n).tolist()

def find_top1(vector):
    client = aiplatform_v1.MatchServiceClient(client_options={"api_endpoint": f"{LOCATION}-aiplatform.googleapis.com"})
    # Send one neighbor query
    req = FindNeighborsRequest(
        index_endpoint=f"projects/{PROJECT}/locations/{LOCATION}/indexEndpoints/{INDEX_ENDPOINT}",
        deployed_index_id=DEPLOYED_INDEX_ID,
        queries=[FindNeighborsRequest.Query(
            neighbor_count=1,
            datapoint= aiplatform_v1.IndexDatapoint(
                datapoint_id="probe",
                feature_vector=normalize(vector)
            )
        )]
    )
    resp = client.find_neighbors(request=req)
    # resp.nearest_neighbors[0].neighbors => list of (datapoint, distance)
    if not resp.nearest_neighbors:
        return None
    nn = resp.nearest_neighbors[0].neighbors
    if not nn:
        return None
    top = nn[0]
    return {"id": top.datapoint.datapoint_id, "score": float(top.distance)}  # distance ~ 1 - cosine if normalized
```

*   End‑to‑end patterns for creating/deploying and querying are in Google’s quickstart and official notebooks. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/docs/vector-search/quickstart), [\[github.com\]](https://github.com/GoogleCloudPlatform/vertex-ai-samples/blob/main/notebooks/official/vector_search/sdk_vector_search_for_indexing.ipynb)

### 5.3 Embeddings with Vertex AI (documents & queries)

```python
# embeddings_vertex.py
from vertexai import generative_models
from vertexai import init as vertex_init

# Docs: gemini-embedding-001 + task_type guidance. 3072 dims max.  
def make_embedder(project: str, location: str, model_id: str = "gemini-embedding-001", task_type: str = "RETRIEVAL_DOCUMENT"):
    vertex_init(project=project, location=location)
    model = generative_models.EmbeddingModel.from_pretrained(model_id)

    def embed_texts(texts, task=task_type):
        # Returns a list of vectors (list[float]) matching the input list
        out = model.get_embeddings(contents=texts, task_type=task)  # shape-aware; server normalizes
        return [e.values for e in out]
    return embed_texts
```

> The docs show the **new Text Embeddings API** including `task_type`, input limits, dimensions, and how to reduce vector size with `outputDimensionality`. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/embeddings/get-text-embeddings)

***

## 6) Wire into your UROS **R (Recognized)** tier

In your existing `evo/laws/uros.py`, `UROSHooks.is_recognized(rule: str) -> bool` simply needs to consult Vertex AI Vector Search:

```python
# evo/adapters/vertex_recognizer.py
from .embeddings_vertex import make_embedder
from .query_vectors import find_top1

class VertexRecognizer:
    def __init__(self, project: str, location: str, endpoint_id: str, deployed_index_id: str,
                 embed_task_for_query="RETRIEVAL_QUERY", model_id="gemini-embedding-001", threshold=0.75):
        self.embed = make_embedder(project, location, model_id=model_id, task_type=embed_task_for_query)
        self.endpoint_id = endpoint_id
        self.deployed_index_id = deployed_index_id
        self.threshold = threshold

    def is_recognized_text(self, text: str) -> bool:
        vec = self.embed([text])[0]
        hit = find_top1(vec)
        if not hit:
            return False
        # For cosine‑like scores: convert Vertex “distance” to similarity if needed
        # If your endpoint reports inner product or cosine, choose a consistent threshold policy.
        similarity = 1.0 - hit["score"]   # example when distance ~ 1 - cosine
        return similarity >= self.threshold
```

And in `run_evo.py`, build the hook and pass it to candidates:

```python
from evo.laws.uros import UROSHooks
from evo.adapters.vertex_recognizer import VertexRecognizer

# Example: --vdb "vertex:project=...,location=us-central1,endpoint=...,deployed=...,threshold=0.78"
def make_vertex_hooks(project, location, endpoint, deployed, threshold=0.75):
    recog = VertexRecognizer(project, location, endpoint, deployed, threshold=threshold)
    return UROSHooks(
        is_recognized=lambda rule: recog.is_recognized_text(rule),
        triage_label=lambda f: None,            # keep Sonnet/your triage pipeline here
        has_sovereign_rule=lambda rule: False,  # wire Opus Forge later
    )
```

> If you prefer to use **LlamaIndex** / **LangChain** wrappers, both provide Vertex AI Vector Search integrations; these still assume you have an index + endpoint deployed. [\[developers...maindex.ai\]](https://developers.llamaindex.ai/python/framework/integrations/vector_stores/vertexaivectorsearchdemo/), [\[docs.langchain.com\]](https://docs.langchain.com/oss/javascript/integrations/vectorstores/googlevertexai)

***

## 7) If your JSONL is **already loaded** (what to do next)

*   **Verify** the index **dimension** matches your model (`gemini-embedding-001` ⇒ up to 3072; older gecko/text‑embedding models ⇒ 768). If not, plan a one‑time rebuild to align the dimensions with your chosen model. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/model-reference/text-embeddings-api)
*   **Decide** whether you want **BATCH\_UPDATE** (periodic, from GCS) or **STREAM\_UPDATE** (online `UpsertDatapoints`) going forward. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/docs/vector-search/create-manage-index)
*   If online, enable the **upsert** code path via `aiplatform_v1.IndexServiceClient` or **gcloud**. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/python/docs/reference/aiplatform/latest/google.cloud.aiplatform_v1.services.index_service.IndexServiceClient), [\[docs.cloud...google.com\]](https://docs.cloud.google.com/python/docs/reference/aiplatform/latest/google.cloud.aiplatform_v1.types.UpsertDatapointsRequest), [\[docs.cloud...google.com\]](https://docs.cloud.google.com/sdk/gcloud/reference/ai/indexes/upsert-datapoints)

***

## 8) Operational tips (performance & cost)

*   Choose **distance** (`COSINE` / `DOT_PRODUCT`) to match your embedding normalization; Vertex AI normalizes embeddings, so cosine and dot product typically give consistent rankings if you’re consistent. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/embeddings/get-text-embeddings)
*   Tune **`treeAhConfig`** (`fractionLeafNodesToSearch`, `leafNodeEmbeddingCount`) and **`shardSize`** for your latency/recall target; this also determines machine types/pricing at the endpoint. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/docs/vector-search/create-manage-index)
*   For **RAG engine** interoperability, follow the stream index requirements and allowed distances. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/rag-engine/use-vertexai-vector-search)

***

## 9) Putting it behind your `run_evo.py` flag

Add a `--vdb` mode for Vertex:

```bash
# Build and deploy index once (console or SDK).
# Then run evo with Vertex-backed recognition:
python run_evo.py \
  --paths . \
  --gens 5 \
  --pre-emit \
  --vdb "vertex:project=my-proj,location=us-central1,endpoint=1234567890,deployed=my-deployed-index,threshold=0.78"
```

Inside `run_evo.py`, parse `--vdb` and set `candidate.notes['uros_hooks'] = make_vertex_hooks(...)`. (You already pass `notes` to candidates in the scaffold.)

***

## 10) Bonus: batch rebuild from GCS (if you want fully managed ingestion)

For **BATCH\_UPDATE**:

1.  Put your **JSONL** (vectors + IDs) into a GCS path; set `contentsDeltaUri` in your **`index_metadata.json`**.
2.  **Create** the index with those parameters; **deploy** to an endpoint; **query** using `MatchService`. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/docs/vector-search/create-manage-index), [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/docs/vector-search/quickstart)

> Google’s notebooks show end‑to‑end creation, deployment, and querying; they’re the fastest reference to validate your pipeline. [\[github.com\]](https://github.com/GoogleCloudPlatform/vertex-ai-samples/blob/main/notebooks/official/vector_search/sdk_vector_search_for_indexing.ipynb)

***

## 11) Where this fits your UROS Ladder

*   **R (Recognized)** now means “top‑1 cosine‑like similarity ≥ threshold” against your canonical pattern bank living in **Vertex AI Vector Search**.
*   You can log per‑run `uros_counts['R']` in the **law suite** and use it as a **fitness** signal to guide your evolutionary daemons. (Your scaffold already collects `uros_counts`.)

***

### Want me to ship a ready‑to‑drop **`evo/adapters/vertex_recognizer.py`** and a `--vdb vertex:...` handler in `run_evo.py`, plus a short README for GCP IAM and index creation?

I can produce a ZIP with those files and minimal samples that assume:

*   you’ve already created an **index** and **index endpoint**,
*   your five JSONL processes are ingested,
*   and you’re ready to flip `UROSHooks` to Vertex.

***

### References

*   **Manage indexes**: index metadata (`contentsDeltaUri`, `dimensions`, distance, shard sizes; batch vs. stream). [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/docs/vector-search/create-manage-index)
*   **Quickstart & notebooks**: create/deploy/query a Vector Search index. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/docs/vector-search/quickstart), [\[github.com\]](https://github.com/GoogleCloudPlatform/vertex-ai-samples/blob/main/notebooks/official/vector_search/sdk_vector_search_for_indexing.ipynb)
*   **RAG Engine integration**: stream index, distance types, dimension match. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/rag-engine/use-vertexai-vector-search)
*   **Text Embeddings API**: models (`gemini-embedding-001`, `text-embedding-005`), task types, limits. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/model-reference/text-embeddings-api), [\[docs.cloud...google.com\]](https://docs.cloud.google.com/vertex-ai/generative-ai/docs/embeddings/get-text-embeddings)
*   **Upsert datapoints** (streaming): Python `IndexServiceClient` + `UpsertDatapointsRequest`; also `gcloud ai indexes upsert-datapoints`. [\[docs.cloud...google.com\]](https://docs.cloud.google.com/python/docs/reference/aiplatform/latest/google.cloud.aiplatform_v1.services.index_service.IndexServiceClient), [\[docs.cloud...google.com\]](https://docs.cloud.google.com/python/docs/reference/aiplatform/latest/google.cloud.aiplatform_v1.types.UpsertDatapointsRequest), [\[docs.cloud...google.com\]](https://docs.cloud.google.com/sdk/gcloud/reference/ai/indexes/upsert-datapoints)
*   **Community integrations** (optional): LlamaIndex & LangChain Vertex Vector Search. [\[developers...maindex.ai\]](https://developers.llamaindex.ai/python/framework/integrations/vector_stores/vertexaivectorsearchdemo/), [\[docs.langchain.com\]](https://docs.langchain.com/oss/javascript/integrations/vectorstores/googlevertexai)

***

Absolutely—here’s an updated **`vertex_upsert.py`** that now:

*   **Reads JSONL from GCS** (`gs://bucket/path/*.jsonl`) as well as local files and stdin.
*   **Includes metadata** on upsert:
    *   **Categorical restricts** (`restricts` list or `namespace/allow/deny` short form),
    *   **Numeric restricts** (`numeric_restricts` with `min`/`max`),
    *   **`crowding`** (mapped to `crowding_tag`) per **`IndexDatapoint`**.

### ⬇️ Download the updated file

*   **`vertex_upsert.py`**  
    **Download:** [vertex\_upsert.py](blob:https://m365.cloud.microsoft/d016b786-5e0f-4fec-9da3-055dca65bac6)  
    **SHA‑256:** `c45c0ac05801db5112ba08fe3e4f3e9b34cb6d1a32bb00abe5bda0982f8d25b2`

***

## What’s new

*   **GCS input**: pass `--input gs://bucket/path/file.jsonl` or a **glob** like `gs://bucket/folder/*.jsonl`. The script streams each blob using the **Cloud Storage Python client**.  
    *(Vertex AI file/index management and vector search setup reference: batch vs. stream, shard sizes, distance measures)*.
*   **Metadata in upsert**: the script maps your JSON to **`IndexDatapoint`** fields used by Vertex AI Vector Search’s filter mechanism:
    *   `restricts`: `[{ "namespace": "cat", "allow": ["sec"], "deny": ["foo"] }]`
    *   `numeric_restricts`: `[{ "namespace": "score", "min": 0.5, "max": 1.0 }]`
    *   `crowding`: `"groupA"` → `crowding_tag`  
        *(Upsert API and request schema)*.

It still supports **on‑the‑fly embeddings** with **Vertex AI Text Embeddings API** (e.g., `gemini-embedding-001`) if a record contains `"text"` but no `"vector"`. Make sure your index **dimension** matches the embedding model and the **distance** is `COSINE` or `DOT_PRODUCT` (as recommended in the Vertex docs).

***

## CLI examples

### A) Local file with vectors + metadata

```bash
python vertex_upsert.py \
  --project YOUR_PROJECT \
  --location us-central1 \
  --index-id YOUR_INDEX_ID_OR_FULL_NAME \
  --input patterns.jsonl \
  --batch-size 256 \
  --normalize
```

### B) GCS JSONL with on‑the‑fly embeddings (document side)

```bash
python vertex_upsert.py \
  --project YOUR_PROJECT \
  --location us-central1 \
  --index-id projects/YOUR_PROJECT/locations/us-central1/indexes/INDEX_ID \
  --input gs://your-bucket/patterns/*.jsonl \
  --embed-model gemini-embedding-001 \
  --embed-task RETRIEVAL_DOCUMENT \
  --batch-size 256
```

**JSONL records (supported shapes)**

```jsonc
// 1) Precomputed vector
{"id": "ITEM_ID", "vector": [0.1, 0.2, ...]}

// 2) Text to embed (document side)
{"id": "ITEM_ID", "text": "Document or pattern description..."}

// 3) Short-form categorical restricts
{"id": "ITEM_ID", "vector": [0.1, 0.2], "namespace": "cat", "allow": ["sec"], "deny": ["foo"]}

// 4) Rich metadata (categorical, numeric, crowding)
{
  "id": "ITEM_ID",
  "text": "Some content to embed...",
  "restricts": [{ "namespace": "cat", "allow": ["sec","policy"], "deny": ["ignore"] }],
  "numeric_restricts": [{ "namespace": "score", "min": 0.50, "max": 1.00 }],
  "crowding": "groupA"
}
```

***

## Notes & references

*   **Vector Search Index**: ensure **`STREAM_UPDATE`** update method for online upserts; pick **distance** (`COSINE`/`DOT_PRODUCT`) and **dimension** to match your embedder. *(Index management & parameters)*.
*   **Upsert API**: implemented via `IndexServiceClient.UpsertDatapoints` with `UpsertDatapointsRequest` and `IndexDatapoint` (supports `restricts`, `numeric_restricts`, `crowding_tag`).
*   **Embeddings**: `gemini-embedding-001` and task types (`RETRIEVAL_DOCUMENT`/`RETRIEVAL_QUERY`), dimensionality options and limits.

***

If you want, I can also:

*   Add **per‑record GCS attachment metadata** mapping (e.g., carry the source blob name into a specific `namespace`/`allow` tag).
*   Add a **dry‑run** mode to validate JSONL and estimated dimensionality before writing.
*   Support **BigQuery** input for large batch feeds.
