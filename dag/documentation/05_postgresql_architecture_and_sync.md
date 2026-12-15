# 05 — Local PostgreSQL Architecture, Dual-Schema Projection & Atomic Sync

- **AuthorityEffect:** None.
- **Primary sources:** [`omega_engine_applications/omega_codex_apps/codex_search/atlas/infrastructure/local_postgres.py`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/infrastructure/local_postgres.py), [`omega_engine_applications/omega_codex_apps/codex_search/atlas/infrastructure/git_dag_projection.py`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/infrastructure/git_dag_projection.py), [`omega_engine_applications/omega_codex_apps/codex_search/atlas/infrastructure/postgres_git_dag_sync.py`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/infrastructure/postgres_git_dag_sync.py), [`omega_engine_applications/omega_codex_apps/codex_search/atlas/supabase_research_memory_schema.sql`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/supabase_research_memory_schema.sql), [`omega_engine_applications/omega_codex_apps/codex_search/atlas/postgres_dag_sync_schema.sql`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/postgres_dag_sync_schema.sql), [`omega_engine_applications/omega_codex_apps/codex_search/atlas/infrastructure/postgres_dag_queries.py`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/infrastructure/postgres_dag_queries.py), [`omega_engine_applications/omega_codex_apps/codex_search/atlas/infrastructure/postgres_memory_store.py`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/infrastructure/postgres_memory_store.py), [`omega_engine_applications/omega_codex_apps/codex_studio/backend/infrastructure/persistence/alembic/versions/0001_codex_studio_6nf_core.py`](../../omega_engine_applications/omega_codex_apps/codex_studio/backend/infrastructure/persistence/alembic/versions/0001_codex_studio_6nf_core.py), [`omega_engine_applications/omega_codex_apps/codex_studio/backend/infrastructure/persistence/alembic/versions/0002_codex_studio_corpus_and_atlas.py`](../../omega_engine_applications/omega_codex_apps/codex_studio/backend/infrastructure/persistence/alembic/versions/0002_codex_studio_corpus_and_atlas.py).

---

## 1. Localhost Connection Contract (`local_postgres_dsn`)

PostgreSQL is the default store for [`omega_memory.py`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py) and shares settings with Codex Studio (`omega_engine_applications/omega_codex_apps/codex_studio`):

1. **Settings discovery:** Reads `CODEX_STUDIO_ENV_FILE` if set; otherwise reads `<repo_root>/.env` (or `<git-common-dir>/../.env` for worktrees), overlaid with process environment variables.
2. **DSN priority:** `explicit` `--postgres-uri` → `CODEX_STUDIO_DATABASE_URL` → `LOCAL_POSTGRES_URI` → `OMEGA_POSTGRES_URI` → fallback `postgresql://postgres@127.0.0.1:5432/omega_codex`.
3. **Strict localhost fence:** Refuses any `host` outside `{"127.0.0.1", "localhost", "::1"}`, any `hostaddr` outside `{"127.0.0.1", "::1"}`, and any `service` / `PGSERVICE` indirection. Sets `connect_timeout=4` and `application_name=codex-dag`. Connection strings and passwords are never printed.
4. **No silent SQLite fallback:** If PostgreSQL is unavailable, commands fail closed rather than silently creating or querying an SQLite file. Offline SQLite requires explicit `--backend sqlite` or `--db <path>`.

---

## 2. Tri-Schema Layout Inside Local PostgreSQL 19 (`omega_codex`)

PostgreSQL 19.0 (`127.0.0.1:5432/omega_codex`, with `vector 0.8.7` and `btree_gist 1.9`) hosts three complementary schemas:

### 2.1 `codex_studio` — 6NF / DKNF-Style Temporal Core (Zero `NULL`, Zero `ARRAY`, Zero Triggers)

Defined by Alembic migrations `0001_codex_studio_6nf_core` and `0002_corpus_and_atlas`:

- **8 closed domain catalogs:**
  - `stage_catalog` (11 spine stages `s01_floor`–`s11_cosmos_horizon` + 4 side rails `x01_branches`–`x04_intake`, keeping `s09_finite_physics_quantum` as one stage)
  - `readiness_color_catalog` (`green`, `yellow`, `red`, `gray`)
  - `bucket_catalog` (`A1`..`U1`, where `A1` displays as `Base`)
  - `edge_kind_catalog` (`proves`, `supplies_terms`, `refines`, `obstructs`, `next_in_spine`, `cites`, plus `0002` additions `derives`, `extends_to`, `motivates_bridge`)
  - `receipt_status_catalog` (`PASS`, `FAIL`, `WARN`, `ERROR`)
  - `tool_kind_catalog` (`lean4`, `cargo_test`, `pytest`, `alembic`, `validator`, `python_oracle`)
  - `source_bucket_catalog` (`DERIVED`, `OWED`, `IMAGINED`)
  - `status_detail_catalog` (all 13 active `status_detail` values mapped to default readiness colors)
- **Entity & revision anchors:** `snapshot_rev(rev_seq, rev_sha256, parent_rev_seq, recorded_at)`, `dag_node(dag_id, created_at)`, `term(term_id, statement, source_rev_seq, created_at)`.
- **18 SCD Type 2 temporal relvars** (`valid_during TSTZRANGE` half-open `[t0, infinity)` with `btree_gist` `EXCLUDE USING gist` non-overlapping constraints and generated `is_current` column; `17` populated on every `CorpusSnapshot` ingest, with `node_embedding` populated separately):
  - Core (`0001`): `node_presence`, `node_stage`, `node_statement` (with `GIN` `statement_tsv`), `node_bucket`, `node_readiness`, `node_embedding` (`vector(384)` HNSW), `dag_edge`, `node_term_link` (`holds_on` / `supplies_terms`), `node_obligation`, `proof_anchor`, `artifact`.
  - Corpus & Atlas (`0002`): `term_definer`, `node_title`, `node_code`, `node_source_layer`, `node_status_detail`, `node_source_bucket`, `atlas_document` (ingesting the `25` `atlas/documentation/` descriptors with legacy `atlas/*` fallback).
- **Range-partitioned immutable receipt ledger:** `receipt` partitioned monthly by `verified_at` (`receipt_2026_10`–`receipt_2027_01`, `receipt_default`).
- **Operational functions & views:** `artifact_receipt_freshness_at(TIMESTAMPTZ)`, `v_artifact_receipt_freshness`, `kwik_kwio_as_of(TIMESTAMPTZ)` (demotes `green` to `yellow` when any bound artifact is stale/missing), `v_kwik_node_knowledge`, `v_kwio_node_obligations`, `v_kwio_llm_gap_queue`, `v_long_rectangle_live`, `v_corpus_parity_summary`.

In [`corpus_mapper.py`](../../omega_engine_applications/omega_codex_apps/codex_studio/backend/domain/services/corpus_mapper.py), `build_corpus_snapshot()` normalizes every v1 node/edge/term/atlas record using the `provisional-v1` layer-to-stage map (`_LAYER_TO_STAGE`, including `0_HOST_AND_ADMISSIONS` → `s01_floor` and unmapped layers → `x04_intake`) and computes deterministic `closure_sha256` hashes via `compute_transitive_closures()` across `derives`, `supplies_terms`, and `proves` parents plus `holds_on` terms.

### 2.2 `omega_memory` — Snapshot-Pinned Research Memory, Hypergraph & Hybrid Search

Defined by [`supabase_research_memory_schema.sql`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/supabase_research_memory_schema.sql) and extended additively by [`postgres_dag_sync_schema.sql`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/postgres_dag_sync_schema.sql):

| Group | Tables / Objects | Purpose |
|---|---|---|
| **Snapshots & Seals** | `snapshots`, `git_dag_sync_manifests` | Anchor each `snapshot_revision` (`is_published`, `snapshot_seq`), `projection_version`, `input_sha256`, `projection_sha256`, `database_sha256`, `studio_rev_seq` FK to `codex_studio.snapshot_rev`, `studio_sha256`, and row `counts`. |
| **Claims & Terms** | `term_versions`, `claim_versions`, `claim_version_terms` | Versioned cards with `card_json`, `packet_context`, generated weighted `fts_doc` `TSVECTOR` (`GIN`), optional `embedding vector(384)` (`HNSW`), and explicit `(claim_id, claim_version)` ↔ `(term_id, term_version)` join rows (`holds_on` vs. `defines_term`). |
| **Taxonomy** | `subject_systems`, `claim_subjects` | Pluggable 7-system registry + per-claim `primary`/`secondary` subject assignments indexed by key and code. |
| **Hypergraph & Edges** | `inference_steps`, `step_premises`, `motivation_links`, `edge_transitions`, `edge_terms_docs` | Conjunctive hyperedges (`step_id, conclusion_version` + `step_premises`), non-deductive `motivation_links` kept separate from deductive steps, and sharded v2 edges + `EdgeTermsDoc` evidence records. |
| **Evidence & Receipts** | `evidence_links`, `verification_runs`, `artifact_locators`, `gate_receipts`, `dag_receipt_blobs`, `dag_receipt_refs`, `storage_objects`, `research_notes` | Source pointers, run records, federated 9-kind locator health (`PRESENT`/`MISSING`/`UNVERIFIED_EXTERNAL`), `GateReceipt` records, and SHA-256-verified raw receipt `BYTEA` (`≤ 32 MiB`, `CHECK (encode(sha256(body), 'hex') = content_sha256)`). |
| **Bounded Prose** | `claim_sections`, `retrieval_chunks` | Canonical 5-field derivation sections and `≤ 320`-word chunks carrying revision-independent `embedding_text_sha256` + `GIN` `fts_doc`. |
| **Search & RLS** | `hybrid_search_claims`, `hybrid_search_claims_filtered`, RLS policies | Snapshot-pinned RRF search combining `websearch_to_tsquery` + `pgvector` cosine distance, defaulting to the latest published snapshot (`created_at DESC, snapshot_seq DESC, snapshot_revision DESC`); RLS grants `SELECT` to `authenticated` and writes only to `service_role`. |

---

## 3. Transactional Direct Git-to-PostgreSQL Sync (`PostgresGitDagSync.sync`)

Running `python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py sync-dag --revision HEAD` streams a committed Git tree directly into both schemas with zero intermediate JSONL files and zero working-tree reliance:

```mermaid
sequenceDiagram
    participant CLI as "omega_memory.py sync-dag"
    participant GIT as "committed_dag / GitDagProjection"
    participant PG as "Local PostgreSQL (codex_studio + omega_memory)"

    CLI->>GIT: Resolve commit SHA & stream tree blobs (<= 32 MiB/blob)
    GIT->>GIT: Check v1/v2 parity, statement hashes, relocations, taxonomy, 5-field sections, F2/Rust receipts
    GIT->>GIT: Compute projector_sha256 & input_sha256
    CLI->>PG: Lock (712438201, 0) & apply additive postgres_dag_sync_schema.sql
    CLI->>PG: _existing() seal check: reuse & return if matching published edition exists
    CLI->>PG: BEGIN shared transaction (READ COMMITTED)
    PG->>PG: Lock (712438201, 1) -> Studio SCD Type 2 COPY diff (codex_studio.*)
    PG->>PG: Lock (712438201, 2) -> Re-check _existing() (rollback if delayed duplicate)
    PG->>PG: INSERT omega_memory.snapshots (is_published = false)
    PG->>PG: Bounded CopyBatches (COPY FROM STDIN, 128 rows / 1 MiB) -> 16 omega_memory tables
    PG->>PG: Deduplicate dag_receipt_blobs (BYTEA) & reuse vectors matching content_sha256
    PG->>PG: database_seal() via server-side cursors across all 16 SEALED_TABLES
    PG->>PG: INSERT git_dag_sync_manifests & UPDATE snapshots SET is_published = true
    PG-->>CLI: COMMIT shared transaction
```

Key safeguards in [`postgres_git_dag_sync.py`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/infrastructure/postgres_git_dag_sync.py):

1. **`projector_sha256` & `input_sha256`:** Binds the exact hashes of the domain/projection/Studio Python source closure, SQL schema, Git revision, `PROJECTION_VERSION` (`omega_codex.direct_git_dag/1`), `INPUT_SCOPE`, and every tracked `(path, blob_oid)` in the Git tree.
2. **Idempotent sealed-edition reuse (`_existing()`):** If `snapshot_revision` already exists in `git_dag_sync_manifests`, verifies `input_sha256`, publication counts, `codex_studio.snapshot_rev` anchor digest, and live `database_seal()` checksum before returning `reused_existing: true`. If a concurrent writer published the edition while `corpus` was being prepared, the delayed writer rolls back its temporary Studio transaction cleanly.
3. **Unpublished-until-sealed:** `omega_memory.snapshots` starts with `is_published = false`, is verified via server-side cursors (`cur.itersize = 128`) across all `16` `SEALED_TABLES` sorted deterministically in UTC, asserts exact `claim_versions` and `edge_transitions` counts, records `git_dag_sync_manifests`, and flips `is_published = true` as the final statement before `COMMIT`.
4. **Error rollback:** Any validation failure, missing receipt, mismatched locator digest, or `before_publish` check failure rolls back **both** `codex_studio` and `omega_memory` changes atomically.

---

## 4. Query Path, Vector Reuse & Library Isolation

- **Read side (`PostgresDagQueries` & `PostgresResearchMemoryStore`):** Every query (`get_result`, `get_dependencies`, `get_edge`, `verify_locators`, `search`, `work_queue`, `build_packet`, `embedding_delta`) pins to a `published` snapshot (`is_published = TRUE`). When `card_json` is populated on `claim_versions`, `_dag_cards_on_conn()` asserts exact field parity between `card_json` and indexed relational columns before returning the card; older snapshots without `card_json` hydrate legacy cards via `_hydrate_legacy_dag_cards()`.
- **RRF ranking alias:** PostgreSQL search ranks via Reciprocal Rank Fusion (`hybrid_search_claims_filtered`). Returned hits expose `ranking_method: "RRF"` and populate `bm25_score` solely as a compatibility alias marked `bm25_score_is_compatibility_alias: True`.
- **No `omega_library` / worker side effects:** `sync-dag` never modifies `omega_library` tables (managed separately by [`omega_engine_applications/omega_codex_apps/codex_search/pg_library/`](../../omega_engine_applications/omega_codex_apps/codex_search/pg_library/cli.py)), never invokes OpenAI or FastEmbed, and reports `paper_ingestion_started: False` and `embeddings_generated: 0` in its output receipt.

---

## 5. `codex_derivations` — Zero-NULL Category-Theoretic Derivation Store (`pgvector` + `GIN`)

Defined in [`codex_derivations_schema.sql`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/codex_derivations_schema.sql) and populated from all `11,416` files under `dag/derivations/` plus `dag/derivation_dag.json` (`4,802` claims, `11,231` edges) and `dag/derivations/lean_receipt_relocations.json` by [`anomalon/omega_engine/operations/operations/dag/derivations_pg_prep.py`](../../anomalon/omega_engine/operations/operations/dag/derivations_pg_prep.py):

### 5.1 Category-Theoretic Structure & Strict Zero-NULL Totality

Every column across all 15 tables in `codex_derivations` is constrained `NOT NULL` (`0` nullable columns verified via `information_schema.columns`) with zero triggers:

1. **Finite Discrete Domain Catalogs (6 tables):** `category_catalog` (`45` categories from `dag/derivations_layout.json` + `root`), `artifact_type_catalog` (`18` closed file/artifact types partitioned by `media_class IN ('text','binary')`), `naming_status_catalog` (`canonical_claim_md`, `canonical_special`, `canonical_snake_case`, `legacy_nonconforming`), `section_kind_catalog` (`7` section kinds), `morphism_kind_catalog` (`10` typed morphism kinds separating deductive edges from provenance/relocation bindings), and `embedding_model_catalog` (`fastembed-bge-small-en-v1.5`, `384` dims).
2. **Objects `Ob(C)` & Text/Binary Coproduct:**
   - `derivation_object` (`fillfactor = 90`): narrow hot metadata row per file keyed by deterministic UUIDv5 `object_id` and unique `DRV-...` `canonical_code`, keeping `normalized_slug`, `file_extension`, `category_code`, `artifact_type_code`, `naming_status_code`, `content_sha256`, `byte_size`, and `ingested_revision`.
   - `derivation_text_body` (monomorphism into `derivation_object` for the `11,296` UTF-8 text objects; zero NULL `body_text`; stored `GENERATED ALWAYS` `fts_doc TSVECTOR` + `metadata_jsonb JSONB`).
   - `derivation_binary_meta` (disjoint monomorphism for the `120` binary objects—PDF, PNG, GZ, SAT binary—avoiding nullable text columns).
   - `derivation_section`: `63,123` parsed Markdown headings, 5-field claim blocks, `countermodel:`/`obstructs:` lines, and concise JSON receipt summaries with `text_sha256` and generated `fts_doc`.
   - `derivation_embedding`: content-addressed `public.vector(384)` store keyed by `(text_sha256, model_code)` with `HNSW (vector_cosine_ops)` (`m = 16, ef_construction = 64`), decoupling vectors from file moves.
   - `dag_claim_object`: all `4,802` canonical claims with generated `fts_doc`.
3. **Morphisms `Hom(A, B)`:** `dag_morphism` (`11,231` claim-to-claim morphisms), `derivation_claim_morphism` (`10,854` file-to-claim functorial bindings across `owns_claim`, `receipt_for_claim`, `cites_claim`, and `ledger_mentions_claim`), and `object_relocation_morphism` (`1,308` historical path transport links into `dag/derivations/`).

### 5.2 Fast Writes (`COPY` Staging) & Indexed Reads (`GIN`, Covering B-Tree, `HNSW`)

- **Write path:** `derivations_pg_prep.py` streams rows via PostgreSQL `COPY ... FROM STDIN` into `ON COMMIT DROP` temporary staging tables and reconciles inside one transaction via set-based `INSERT ... ON CONFLICT DO UPDATE` and orphan cleanup (`11,416` objects, `63,123` sections, `4,802` claims, and `22,085` morphisms loaded cleanly).
- **Index coverage:** Every foreign key is indexed, `derivation_object` has covering `INCLUDE` B-tree indexes, `derivation_text_body`/`derivation_section`/`dag_claim_object` carry `GIN (fts_doc)` and `GIN (metadata_jsonb jsonb_path_ops)`, and `derivation_embedding` carries `HNSW (embedding vector_cosine_ops)`.
- **Hybrid SQL functions:** `codex_derivations.search_text_derivations(...)` (GIN FTS + category/type filter) and `codex_derivations.search_hybrid_sections(...)` (60-rank RRF combining GIN FTS and HNSW cosine similarity).
