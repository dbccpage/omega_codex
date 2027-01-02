# Codex Studio (Slice 1: 6NF + Zero-NULL PostgreSQL Core)

Unified Clean Architecture application consolidating the derivation reader, search/memory engine, and paper verification workflows while leaving legacy `omega_engine_applications/omega_codex_apps/codex_reader`, `omega_engine_applications/omega_codex_apps/codex_search`, `omega_engine_applications/omega_codex_apps/codex_papers`, and `omega_engine_applications/omega_codex_apps/codex_omega_one` untouched.

## Slice 1 Scope

- **Pure Domain & Application Layers:** ROP (`Result`, `Ok`, `Err`, `Refusal`), strict value objects (`DagId`, `Sha256Digest`, `StageKey` keeping `s09_finite_physics_quantum` as one stage), deterministic transitive closure hashing (`compute_transitive_closures`), and `VerifySchemaInvariantsUseCase`.
- **PostgreSQL 19 + Alembic 6NF Schema (`codex_studio`):**
  - Classical 1NF -> 6NF + DKNF-style closed catalogs (`stage_catalog`, `readiness_color_catalog`, `bucket_catalog`, `edge_kind_catalog`, `receipt_status_catalog`, `tool_kind_catalog`).
  - Zero `NULL` base columns, zero `ARRAY` columns, zero database triggers.
  - Temporal relvars (`valid_during TSTZRANGE` with `'infinity'::timestamptz` open intervals and `btree_gist` `EXCLUDE USING gist` non-overlapping constraints).
  - Monthly range-partitioned immutable `receipt` ledger plus `pgvector(384)` HNSW and `TSVECTOR` GIN indexes.
  - Zero-NULL operational views (`v_artifact_receipt_freshness`, `v_kwik_node_knowledge`, `v_kwio_node_obligations`, `v_kwio_llm_gap_queue`, `v_long_rectangle_live`) and `kwik_kwio_as_of(TIMESTAMPTZ)` time-travel query.

## Slice 2 Scope (Corpus Snapshot Importer, SCD Type 2 Diff & Atlas Registry)

- Deterministic corpus validation and mapping (`build_corpus_snapshot`) ingesting all 4,802 nodes, 11,231 edges, 120 `terms_catalog` entries, `holds_on` / `supplies_terms` links, proof anchors, open obligations, and all 25 top-level `atlas/` documents (including `external_lean_sources.md`).
- Alembic migration `0002_codex_studio_corpus_and_atlas` adding closed catalogs (`source_bucket_catalog`, `status_detail_catalog`), 6NF temporal relvars (`node_title`, `node_code`, `node_source_layer`, `node_status_detail`, `node_source_bucket`, `atlas_document`), and `v_corpus_parity_summary`.
- Idempotent PostgreSQL `COPY` + set-based SCD Type 2 diff engine (`PostgresCorpusIngestRepository`) + CLI (`py -3.12 -m omega_engine_applications.omega_codex_apps.codex_studio.backend.entrypoints.ingest_cli`).

## Local Verification (Windows + Localhost PostgreSQL 19)

```powershell
$env:PYTHONPATH = "$PWD"
uvx ruff@0.17.6 check omega_engine_applications/omega_codex_apps/codex_studio
py -3.12 -m pytest --basetemp=.tmp_verify omega_engine_applications/omega_codex_apps/codex_studio/backend/tests -v
```


## Snapshot contract

The version 2 digest covers every normalized snapshot field. Artifact objects
are hashed as canonical JSON. Lean and Rust locators are collected from the
nested object and the legacy top-level fields. The resulting locator hashes
identify references; the import does not reopen or verify the referenced files.

The stage mapping is `provisional-v1`. `node_source_layer` preserves the source
layer label. The stable bucket code `A1` displays as “Base”. `holds_on` requires
a list of strings. `defines_terms` accepts a list of strings or an empty value
represented by null or an absent field. The term ID supplies the immutable
label; `term_definer` records the changing node relationship.

A replay reuses the tip when its digest matches. Restoring a previously recorded
snapshot makes a new revision. The PostgreSQL adapter uses a transaction
advisory lock and reads the revision tip at READ COMMITTED after acquiring the
lock. A different snapshot requires a strictly later finite effective time. Live views show data effective at the transaction
time, and receipts must match both the artifact and its owner by that time.
A removed node remains available in its earlier intervals.

Migrations 0001 and 0002 were revised on the unmerged feature branch for
fresh databases. Migration 0002 rejects downgrade while stored edges reference
the three kinds it introduced. Rebuild disposable databases from the repaired
head before comparing results.
