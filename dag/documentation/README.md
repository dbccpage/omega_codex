# Omega Codex DAG, Derivations, Taxonomy & Local PostgreSQL Guide

- **AuthorityEffect:** None. (Prose documentation only; executable enforcement lives in the Rust gate binaries and Python/PostgreSQL suites.)
- **Verified baseline commit:** `00edc34c8b9d9f5944a1a44fc6684772a0cd2a43` (with cleaned DAG/v2, `atlas/documentation/` layout, and `codex_derivations` schema synchronized locally)
- **Scope:** How [`dag/`](../README.md) (v1 monograph, sharded graph store under `dag/v2/`, spine, terms, derivations, taxonomy) and the 25 preservation files in [`atlas/documentation/`](../../atlas/documentation/claims_and_dag/README.md) work together with the local PostgreSQL database (`codex_studio`, `omega_memory`, and `codex_derivations` schemas) and static reader.

---

## 1. End-to-End Architecture

Git holds the authoritative committed sources. The local PostgreSQL 19 cluster (`127.0.0.1:5432/omega_codex` by default) serves three schemas:

1. **`codex_studio`** — 6NF / DKNF-style SCD Type 2 temporal core (`valid_during TSTZRANGE` + `btree_gist` exclusion constraints), tracking node presence, stages, readiness colors, edges, term links, obligations, proof anchors, transitive closure artifacts, and the 25 `atlas/documentation/` descriptors.
2. **`omega_memory`** — Snapshot-pinned research memory, hyperedges (`inference_steps` / `step_premises`), non-deductive `motivation_links`, sharded graph `edge_transitions` / `edge_terms_docs` / `artifact_locators` / `gate_receipts`, canonical five-field `claim_sections`, bounded `retrieval_chunks`, SHA-256-verified `dag_receipt_blobs`, and hybrid FTS (`GIN`) + `pgvector(384)` RRF search.
3. **`codex_derivations`** — Zero-NULL category-theoretic derivation object and morphism store populated directly from all `11,416` files under `dag/derivations/`, `4,802` `dag_claim_object` nodes, and `11,231` `dag_morphism` edges via single-transaction `COPY ... FROM STDIN` (`anomalon/omega_engine/operations/operations/dag/derivations_pg_prep.py`), separating narrow hot metadata (`derivation_object`) from the text/binary coproduct (`derivation_text_body` + `derivation_binary_meta`), content-addressed `pgvector(384)` HNSW embeddings, `GIN` FTS / `jsonb_path_ops` indexes, and `derivation_claim_morphism` bindings.

```mermaid
flowchart TD
    subgraph GIT["Authoritative Git Sources (Fixed Commit)"]
        V1["dag/derivation_dag.json (v1: 4,802 nodes, 11,231 edges)"]
        V2["dag/v2/ (sharded nodes, edges, manifest, receipts)"]
        DRV["dag/derivations/ (11,416 files: prose, Lean/Rust receipts)"]
        TAX["dag/taxonomy/ (7 subject systems, TSV crosswalks, reviews)"]
        ATL["atlas/documentation/ (25 preserved files)"]
    end

    subgraph PROJ["Committed Snapshot Validation & Projection"]
        GDP["GitDagProjection (git_dag_projection.py)"]
        MAP["build_corpus_snapshot (corpus_mapper.py)"]
        PREP["derivations_pg_prep.py (COPY ETL)"]
    end

    subgraph PG["Local PostgreSQL 19 (omega_codex)"]
        CS["codex_studio schema (6NF SCD Type 2 relvars + views)"]
        OM["omega_memory schema (cards, hypergraph, receipts, FTS/vector)"]
        CD["codex_derivations schema (Zero-NULL Ob/Hom, GIN, HNSW)"]
    end

    subgraph CONS["Local & Static Consumers"]
        CLI["omega_memory.py CLI (build-packet, search, work-queue, check-card)"]
        STU["codex_studio views (v_kwik_node_knowledge, v_kwio_llm_gap_queue)"]
        SITE["build_reader_site.py (Vercel static heatmap + pilot + ./atlas/)"]
    end

    V1 --> GDP
    V2 --> GDP
    DRV --> GDP
    TAX --> GDP
    V1 --> MAP
    ATL --> MAP
    DRV --> PREP
    V1 --> PREP

    GDP -->|"COPY batches + database_seal()"| OM
    MAP -->|"COPY staging + SCD Type 2 diff"| CS
    CS -.->|"studio_rev_seq anchor"| OM
    PREP -->|"COPY staging + ON CONFLICT"| CD

    OM --> CLI
    CS --> STU
    V2 --> SITE
    ATL --> SITE
```

---

## 2. Core Invariants Across All Layers

- **Terms (between-party agreements):** A result holds only **on terms**—what must hold between the parties for the result to count (`holds_on`, `defines_terms`, `supplies_terms`, `terms_catalog`). Terms are explicit between-party contracts and remain distinct from Lean kernel axioms (`propext`, `Quot.sound`, `Classical.choice`). Catalog membership alone never supplies a term; every required term on a node must be supplied by an explicit `supplies_terms` edge or local hypothesis discharge.
- **Separation of judgment axes:** Byte identity (`sha256`), artifact locator presence, executable replay receipt, claim-to-prose correspondence (`claim_alignment`), scoped support, research outcome (`DERIVED` / `OWED` / `IMAGINED` + `status_detail`), and operational authorization (`gate_status`) are tracked separately. A valid receipt hash does not prove prose correspondence (`DER-49` is the canonical discrepancy case).
- **Joint premises vs. alternative routes:** A single derivation route (`inference_steps`) conjunctively requires all of its `step_premises`; multiple routes to the same conclusion are alternatives. Non-deductive links (`motivates_bridge`) are stored separately from deductive hyperedges (`derives`, `supplies_terms`, `extends_to`, `discharges`) and excluded from deductive acyclicity checks.
- **Git is authoritative; PostgreSQL is local and rebuildable:** `omega_memory.py sync-dag` streams committed Git blobs (`HEAD` or an explicit commit) into localhost PostgreSQL (`127.0.0.1` / `::1`) without creating intermediate JSONL files or silently falling back to SQLite. SQLite remains an explicitly requested offline cache (`--backend sqlite --db ...`).
- **Isolation from paper ingestion and embedding workers:** Direct DAG refresh does not touch `omega_library` tables, never triggers external paper ingestion, and generates `0` new embeddings (reusing existing `vector(384)` vectors only when `content_sha256` matches).
- **Atlas 25-file preservation:** The 25 immediate regular files under [`atlas/documentation/`](../../atlas/documentation/README.md) (`-text -whitespace` in `.gitattributes`) are preserved byte-for-byte as historical/foundational inputs alongside generated views; `atlas/papers/` and `atlas/archive/` stay outside the 25-file active index.

---

## 3. Current Corpus Snapshot & `codex_derivations` Metrics

[Current catalogue summary](../taxonomy/summary.json) · [Current v2 manifest](../v2/manifest.json) · [Clean DAG audit](dag_clean_audit.json) · [PostgreSQL catalog summary](../derivations_pg_catalog_summary.json)

| Metric | Live Value | Source of Truth |
|---|---:|---|
| Canonical nodes | `4,802` (`2,096 DERIVED`, `2,696 OWED`, `10 IMAGINED`) | [`dag/derivation_dag.json`](../derivation_dag.json), [`dag/v2/manifest.json`](../v2/manifest.json) |
| Edges | `11,231` (`4,982 supplies_terms`, `2,837 motivates_bridge`, `1,971 extends_to`, `1,441 derives`) | [`dag/derivation_dag.json`](../derivation_dag.json), [`dag/v2/README.md`](../v2/README.md) |
| Sharded store `snapshot_seq` / `terms_docs` | `snapshot_seq: 50` / `terms_docs: 0` (all `11,231` edges `LEGACY_UNATTESTED`) | [`dag/v2/manifest.json`](../v2/manifest.json) |
| Sharded store node `gate_status` | `LEGACY_UNATTESTED: 2,377`, `OWED: 1,427`, `APPROVED: 998` | [`dag/v2/README.md`](../v2/README.md) |
| Terms catalog / Open queue | `120` terms / `1,352` open | [`dag/terms_ledger.md`](../terms_ledger.md), [`dag/next_owed.md`](../next_owed.md) |
| Lean 4.33.0 inventory & bindings | `969` modules, `23,661` theorems, `617` matching digests (`516` direct + `101` relocated) | [`dag/v2/indexes/lean_inventory.json`](../v2/indexes/lean_inventory.json), [`dag/taxonomy/summary.json`](../taxonomy/summary.json) |
| `dag/derivations/` DB prep (`codex_derivations`) | `11,416` objects (`11,296` text + `120` binary), `63,123` sections, `10,854` claim bindings, `0` NULL columns | [`dag/derivations_pg_catalog_summary.json`](../derivations_pg_catalog_summary.json), [`codex_derivations_schema.sql`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/codex_derivations_schema.sql) |
| Taxonomy & estate tracking | `4,802` reviewed rows (`4,433` statement-reviewed), `7` subject systems, `4,755` tracked + `18` missing artifact rows | [`dag/taxonomy/summary.json`](../taxonomy/summary.json), [`dag/taxonomy/subject_systems.json`](../taxonomy/subject_systems.json) |
| Atlas preservation files (`atlas/documentation/`) | `25` files (`2` HTML, `4` SVG, `3` PDF, `8` TSV, `6` MD, `1` JSON, `1` YAML) | [`atlas/documentation/claims_and_dag/README.md`](../../atlas/documentation/claims_and_dag/README.md), [`dag_v2_reader.py`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/domain/services/dag_v2_reader.py) |

---

## 4. Document Map

| Document | Focus |
|---|---|
| [01 — `dag/` Store, Sharded Graph, Spine & Terms](01_dag_store_and_schema.md) | Layout of `dag/`, v1/v2 binding (`snapshot_seq: 50`), path custody for `dag/v2/`, `dag_v2.schema.json`, 9 `ArtifactLocator` types, `codex_spine.json`, `terms_ledger.md`, and `next_owed.md`. |
| [02 — Derivations & Evidence Custody](02_derivations_and_evidence_custody.md) | Topic folders under `dag/derivations/` (`11,416` files across `44` top-level folders), canonical 5-field claim prose, Lean/Rust relocations, `gated_execution_receipt/2` checks, repair ledgers, and DB prep. |
| [03 — Taxonomy & Subject Classification](03_taxonomy_and_subject_classification.md) | `dag/taxonomy/` tables, 7 pluggable subject systems, review comparisons, estate crosswalks, and PostgreSQL subject filtering. |
| [04 — `atlas/documentation/` Artifacts & Vercel Reader](04_atlas_artifacts_and_reader_integration.md) | The 25 preserved files under `atlas/documentation/`, `resolve_atlas_25_dir`, `build_reader_site.py` + `middleware.js` Vercel hosting, reading guides, and 3-page pilot manifests. |
| [05 — Local PostgreSQL Architecture & `codex_derivations`](05_postgresql_architecture_and_sync.md) | `codex_studio`, `omega_memory`, and the new zero-NULL category-theoretic `codex_derivations` schema (`pgvector` HNSW + `GIN` + `COPY` ETL + `EXPLAIN ANALYZE`). |
| [06 — Operational Workflows & Verification](06_operational_workflows_and_verification.md) | CLI workflows (`clean_derivation_dag.py`, `derivations_pg_prep.py`, `sync-dag`, `catalogue`, `migrate_v1_to_v2`, `build_reader_site`) and honest current status. |
| [07 — RN-023 / RN-024 Audit (2026-12-25)](07_rn023_rn024_audit_2026-12-25.md) | Representation-limits audit of the DAG (schema capability vs. population for failed arguments, counterexamples, scope restrictions, provenance) and the dissolution preservation rule (RN-024) adopted in doc 02 §5. |

---

## 5. Consolidation & Relocated Python Tooling

- **Relocated DAG Python tools and E2E tests:** Standalone DAG operational Python scripts (`migrate_v1_to_v2.py`, `repair_evidence_paths.py`, `rebuild_f2_replay_sources.py`, `catalogue.py`, `compare_inventory.py`, and their unit tests) and the 4-tier DAG v2 E2E test suite (`e2e_dag_v2/`) live under [`anomalon/omega_engine/operations/operations/dag/`](../../anomalon/omega_engine/operations/operations/dag/README.md), while data files, schemas, receipts, and frozen derivation replay scripts stay under [`dag/`](../../dag/README.md).
- **`plans/dag_v2/` retirement:** The earlier planning suite previously stored under `plans/dag_v2/` has been retired and removed from the repository; its live runtime artifacts (`pilot_current_manifest.json` and `pilot_source_manifest.json`) were relocated byte-for-byte into [`omega_engine_applications/omega_codex_apps/codex_search/atlas/pilot_manifests/`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/pilot_manifests/pilot_current_manifest.json), and its architectural design decisions, operational PostgreSQL workflow, evidence-repair records, and remaining verification status are consolidated in this documentation set.
