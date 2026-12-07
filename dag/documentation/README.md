# Omega Codex DAG, Derivations, Taxonomy & Local PostgreSQL Guide

- **AuthorityEffect:** None. (Prose documentation only; executable enforcement lives in the Rust gate binaries and Python/PostgreSQL suites.)
- **Verified baseline commit:** `9e370b253c45c44d32215640ce85e678d7726d35`
- **Scope:** How [`dag/`](../../dag/README.md) (v1 monograph, sharded v2 store, spine, terms, derivations, taxonomy) and the 25 top-level preservation files in [`atlas/`](../../atlas/README.md) (excluding `atlas/archive/`) work together with the local PostgreSQL database (`codex_studio` and `omega_memory` schemas) and static reader.

---

## 1. End-to-End Architecture

Git holds the authoritative committed sources. The local PostgreSQL cluster (`127.0.0.1:5432/omega_codex` by default) serves two synchronized schemas inside a single transaction when refreshed via [`omega_memory.py sync-dag`](../../apps/codex_search/atlas/omega_memory.py):

1. **`codex_studio`** — 6NF / DKNF-style SCD Type 2 temporal core (`valid_during TSTZRANGE` + `btree_gist` exclusion constraints), tracking node presence, stages, readiness colors, edges, term links, obligations, proof anchors, transitive closure artifacts, and the 25 top-level `atlas/` descriptors.
2. **`omega_memory`** — Snapshot-pinned research memory, hyperedges (`inference_steps` / `step_premises`), non-deductive `motivation_links`, DAG v2 `edge_transitions` / `edge_terms_docs` / `artifact_locators` / `gate_receipts`, canonical five-field `claim_sections`, bounded `retrieval_chunks`, SHA-256-verified `dag_receipt_blobs`, and hybrid FTS (`GIN`) + `pgvector(384)` RRF search.

```mermaid
flowchart TD
    subgraph GIT["Authoritative Git Sources (Fixed Commit)"]
        V1["dag/derivation_dag.json (v1: 4,802 nodes, 11,231 edges)"]
        V2["dag/v2/ (sharded nodes, edges, manifest, receipts)"]
        DRV["dag/derivations/ (5-field claim prose, Lean/Rust receipts)"]
        TAX["dag/taxonomy/ (7 subject systems, TSV crosswalks, reviews)"]
        ATL["atlas/ (25 top-level files; excludes atlas/archive/)"]
    end

    subgraph PROJ["Committed Snapshot Validation & Projection"]
        GDP["GitDagProjection (git_dag_projection.py)"]
        MAP["build_corpus_snapshot (corpus_mapper.py)"]
        RUST["Rust Sovereign Gate (dag_v2_gate, validate_derivation_dag)"]
    end

    subgraph PG["Local PostgreSQL (Shared Single Transaction)"]
        CS["codex_studio schema (6NF SCD Type 2 relvars + views)"]
        OM["omega_memory schema (cards, hypergraph, receipts, FTS/vector)"]
    end

    subgraph CONS["Local & Static Consumers"]
        CLI["omega_memory.py CLI (build-packet, search, work-queue, check-card)"]
        STU["codex_studio views (v_kwik_node_knowledge, v_kwio_llm_gap_queue)"]
        SITE["build_reader_site.py (thin heatmap, reading guides, 3-page pilot)"]
    end

    V1 --> GDP
    V2 --> GDP
    DRV --> GDP
    TAX --> GDP
    V1 --> MAP
    ATL --> MAP
    V2 --> RUST

    GDP -->|"COPY batches + database_seal()"| OM
    MAP -->|"COPY staging + SCD Type 2 diff"| CS
    CS -.->|"studio_rev_seq anchor"| OM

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
- **Atlas 25-file preservation:** The 25 immediate regular files under [`atlas/`](../../atlas/README.md) (`-text -whitespace` in `.gitattributes`) are preserved byte-for-byte as historical/foundational inputs alongside generated views; `atlas/archive/` is outside this active index and documented only as an excluded boundary.

---

## 3. Corpus snapshot at `9e370b253c45c44d32215640ce85e678d7726d35`

The table records that revision. For the present edition, the catalogue summary reports source/receipt matches and changed digests, and the v2 manifest gives the registered module and theorem-check counts. [Current catalogue summary](../../dag/taxonomy/summary.json) · [Current v2 manifest](../../dag/v2/manifest.json)

| Metric | Live Value | Source of Truth |
|---|---:|---|
| Canonical nodes | `4,802` (`2,096 DERIVED`, `2,696 OWED`, `10 IMAGINED`) | [`dag/derivation_dag.json`](../../dag/derivation_dag.json), [`dag/v2/manifest.json`](../../dag/v2/manifest.json) |
| Edges | `11,231` (`4,982 supplies_terms`, `2,835 motivates_bridge`, `1,971 extends_to`, `1,443 derives`) | [`dag/derivation_dag.json`](../../dag/derivation_dag.json), [`dag/v2/edges/`](../../dag/v2/README.md) |
| DAG v2 `snapshot_seq` / `terms_docs` | `snapshot_seq: 37` / `terms_docs: 0` (all `11,231` edges `LEGACY_UNATTESTED`) | [`dag/v2/manifest.json`](../../dag/v2/manifest.json) |
| DAG v2 node `gate_status` | `LEGACY_UNATTESTED: 2,365`, `OWED: 1,427`, `APPROVED: 981`, `NEEDS_RE_REVIEW: 29` | [`dag/v2/nodes/`](../../dag/v2/README.md) |
| Terms catalog / Open queue | `120` terms (`94 OPEN`, `26` retired) / `1,352` open (`1,069` ready, `283` blocked) | [`dag/terms_ledger.md`](../../dag/terms_ledger.md), [`dag/next_owed.md`](../../dag/next_owed.md) |
| Lean 4.33.0 inventory & bindings | `968` modules, `23,623` theorems, `968` matching source/receipt bindings | [`dag/v2/indexes/lean_inventory.json`](../../dag/v2/indexes/lean_inventory.json), [`dag/taxonomy/summary.json`](../../dag/taxonomy/summary.json) |
| Taxonomy & estate tracking | `4,802` reviewed rows (`4,433` statement-reviewed), `7` subject systems, `4,774` tracked artifacts | [`dag/taxonomy/summary.json`](../../dag/taxonomy/summary.json), [`dag/taxonomy/subject_systems.json`](../../dag/taxonomy/subject_systems.json) |
| Top-level `atlas/` files | `25` files (`2` HTML, `4` SVG, `3` PDF, `8` TSV, `6` MD, `1` JSON, `1` YAML) | [`atlas/README.md`](../../atlas/README.md), [`dag_v2_reader.py`](../../apps/codex_search/atlas/domain/services/dag_v2_reader.py) |

---

## 4. Document Map

| Document | Focus |
|---|---|
| [01 — `dag/` Store, v2 Shards, Spine & Terms](01_dag_store_and_schema.md) | Layout of `dag/`, v1/v2 binding, `dag_v2.schema.json` entities, 9 `ArtifactLocator` types, `codex_spine.json`, `terms_ledger.md`, `next_owed.md`, and the Rust 9-check `dag_v2_gate`. |
| [02 — Derivations & Evidence Custody](02_derivations_and_evidence_custody.md) | Topic folders under `dag/derivations/`, canonical 5-field claim prose, Lean/Rust relocations, `gated_execution_receipt/2` checks, repair ledgers, and correspondence vs. byte custody. |
| [03 — Taxonomy & Subject Classification](03_taxonomy_and_subject_classification.md) | `dag/taxonomy/` tables, 7 pluggable subject systems (`MSC2020`, `PhySH`, `PhilPapers`, `IEEE`, `MeSH`, `ATLA`, `ACM_CCS`), review comparisons, estate crosswalks, and PostgreSQL subject filtering. |
| [04 — Top-Level `atlas/` Artifacts & Reader Integration](04_atlas_artifacts_and_reader_integration.md) | The 25 preserved `atlas/` files (excluding `atlas/archive/`), TSV contracts, `PROVENANCE.json`, `external_lean_sources.md`, `codex_studio.atlas_document`, static reader, and 3-page pilot manifests. |
| [05 — Local PostgreSQL Architecture & Atomic Sync](05_postgresql_architecture_and_sync.md) | Localhost DSN resolution, `codex_studio` 6NF SCD Type 2 schema, `omega_memory` hypergraph/receipt/FTS/pgvector schema, `GitDagProjection`, `PostgresGitDagSync`, and sealed publication. |
| [06 — Operational Workflows & Verification](06_operational_workflows_and_verification.md) | Exact CLI workflows (`sync-dag`, `build-packet`, `work-queue`, `check-card`, `embedding-delta`, taxonomy checks, Rust gates, reader build) and current open obligations / design dispositions. |

---

## 5. Consolidation & Relocated Python Tooling

- **Relocated DAG Python tools and E2E tests:** Standalone DAG operational Python scripts (`migrate_v1_to_v2.py`, `repair_evidence_paths.py`, `rebuild_f2_replay_sources.py`, `catalogue.py`, `compare_inventory.py`, and their unit tests) and the 4-tier DAG v2 E2E test suite (`e2e_dag_v2/`) live under [`operations/dag/`](../../operations/dag/README.md), while data files, schemas, receipts, and frozen derivation replay scripts stay under [`dag/`](../../dag/README.md).
- **`plans/dag_v2/` retirement:** The earlier planning suite previously stored under `plans/dag_v2/` has been retired and removed from the repository; its live runtime artifacts (`pilot_current_manifest.json` and `pilot_source_manifest.json`) were relocated byte-for-byte into [`apps/codex_search/atlas/pilot_manifests/`](../../apps/codex_search/atlas/pilot_manifests/pilot_current_manifest.json), and its architectural design decisions, operational PostgreSQL workflow, evidence-repair records, and remaining verification status are consolidated in this documentation set.
