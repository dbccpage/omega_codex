# Codex Studio (Slice 1: 6NF + Zero-NULL PostgreSQL Core)

Unified Clean Architecture application consolidating the derivation reader, search/memory engine, and paper verification workflows while leaving legacy `apps/codex_reader`, `apps/codex_search`, `apps/codex_papers`, and `apps/codex_omega_one` untouched.

## Slice 1 Scope

- **Pure Domain & Application Layers:** ROP (`Result`, `Ok`, `Err`, `Refusal`), strict value objects (`DagId`, `Sha256Digest`, `StageKey` keeping `s09_finite_physics_quantum` as one stage), deterministic transitive closure hashing (`compute_transitive_closures`), and `VerifySchemaInvariantsUseCase`.
- **PostgreSQL 19 + Alembic 6NF Schema (`codex_studio`):**
  - Classical 1NF -> 6NF + DKNF-style closed catalogs (`stage_catalog`, `readiness_color_catalog`, `bucket_catalog`, `edge_kind_catalog`, `receipt_status_catalog`, `tool_kind_catalog`).
  - Zero `NULL` base columns, zero `ARRAY` columns, zero database triggers.
  - Temporal relvars (`valid_during TSTZRANGE` with `'infinity'::timestamptz` open intervals and `btree_gist` `EXCLUDE USING gist` non-overlapping constraints).
  - Monthly range-partitioned immutable `receipt` ledger plus `pgvector(384)` HNSW and `TSVECTOR` GIN indexes.
  - Zero-NULL operational views (`v_artifact_receipt_freshness`, `v_kwik_node_knowledge`, `v_kwio_node_obligations`, `v_kwio_llm_gap_queue`, `v_long_rectangle_live`) and `kwik_kwio_as_of(TIMESTAMPTZ)` time-travel query.

## Local Verification (Windows + Localhost PostgreSQL 19)

```powershell
$env:PYTHONPATH = "$PWD"
py -3.12 -m ruff check apps/codex_studio
py -3.12 -m pytest --basetemp=.tmp_verify apps/codex_studio/backend/tests -v
```
