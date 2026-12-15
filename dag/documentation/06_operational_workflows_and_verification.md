# 06 — Operational Workflows, CLI Reference, Verification Gates & Open Status

- **AuthorityEffect:** None.
- **Primary sources:** [`omega_engine_applications/omega_codex_apps/codex_search/atlas/README.md`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/README.md), [`omega_engine_applications/omega_codex_apps/codex_search/atlas/controllers/cli_memory.py`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/controllers/cli_memory.py), [`dag/taxonomy/README.md`](../../dag/taxonomy/README.md), [`dag/v2/README.md`](../../dag/v2/README.md), [`CONTRIBUTING.md`](../../CONTRIBUTING.md), [`AGENTS.md`](../../AGENTS.md).

---

## 1. Local PostgreSQL DAG Refresh & Inspection (`omega_memory.py`)

Run from the repository root after committing derivation, DAG, or taxonomy changes:

```sh
# 1. Validate inputs without database writes
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py sync-dag --revision HEAD --dry-run

# 2. Stream committed Git edition directly into local PostgreSQL (codex_studio + omega_memory)
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py sync-dag --revision HEAD

# 3. Assemble a bounded research packet (default 3,000 estimated tokens; cap 4,000)
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py build-packet "OWE-51 DER-52" --token-budget 3000

# 4. Exact lookup (ID, code, descriptive slug, or Lean theorem) and source fetch
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py get-result DER-52
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py fetch-source dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md --revision HEAD --start-line 52 --end-line 58

# 5. Dependency cone & shared-term clustering
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py get-dependencies DER-52 --depth 2 --term-cluster

# 6. DAG v2 edge, EdgeTermsDoc, and federated locator / GateReceipt inspection
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py get-edge EDGE::DER-102::derives::DER-704
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py verify-locators DER-52 --target-kind node

# 7. Subject-scoped search & work queue triage
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py search "quotient" --subject 68Q45 --limit 8
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py work-queue --limit 0
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py work-queue --queue Q4 --subject 68Q45 --limit 10
```

### Disjoint Work-Queue Routing (`classify_work_queue`)

Cards are assigned deterministically by the first matching rule:

| Queue | Entry Criterion | Next Action |
|---|---|---|
| `Q4` | `effective_status` is `OPEN` or `PRICED_OPEN` | Start from the obligation packet and its recorded countermodels. |
| `Q1` | `missing_registered_rust_paths` is non-empty, or `lean_source_present` without `lean_receipt_present` | Fix the registered path or run the scoped Lean receipt replay locally. |
| `Q2` | `gated_execution_summary == "RECORDED_UNDER_PYTHON"` | Port the assertions to the registered Rust suite and record a fresh run. |
| `Q3` | `bucket == "DERIVED"` without both `lean_receipt_verified` and `rust_current_receipt` | Use the packet to select the missing proof or executable check. |

### Active Claim Edits & Embedding Delta

When editing an active five-field claim dossier, check the card format and compare `embedding_text_sha256` deltas across committed editions:

```sh
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py check-card DER-52 dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py embedding-delta --from-snapshot PREVIOUS_COMMIT --snapshot CURRENT_COMMIT --limit 25
```

### Explicit Offline SQLite Cache & Standalone Studio Ingest

```sh
# Offline SQLite cache (no automatic fallback from PostgreSQL)
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py --backend sqlite --db LOCAL_CACHE.sqlite3 build-db --export-dir EXISTING_BUNDLE
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py --db LOCAL_CACHE.sqlite3 get-result DER-52

# Standalone Codex Studio 6NF ingest (without omega_memory projection)
python -m omega_engine_applications.omega_codex_apps.codex_studio.backend.entrypoints.ingest_cli --repo-root .

# Ephemeral PostgreSQL schema upgrade preflight (requires uv + pgserver)
uv run --offline --python 3.12 --with pgserver --with "psycopg[binary]" python omega_engine_applications/omega_codex_apps/codex_search/atlas/verify_postgres_schema_migration.py --ephemeral
```

---

### DAG Cleaning, Layout Validation & `codex_derivations` PostgreSQL ETL (`anomalon/omega_engine/operations/operations/dag/`)

```sh
# Clean moved paths in dag/derivation_dag.json without altering node statements
python3 -m anomalon.omega_engine.operations.operations.dag.clean_derivation_dag
python3 -m anomalon.omega_engine.operations.operations.dag.clean_derivation_dag --apply

# Validate or refresh the tracked folder/file layout under dag/derivations/
python3 -m anomalon.omega_engine.operations.operations.dag.derivation_layout check
python3 -m anomalon.omega_engine.operations.operations.dag.derivation_layout refresh

# Apply codex_derivations DDL, COPY-load dag/derivations/ + DAG, and verify ZERO NULLs & EXPLAIN plans
python3 -m anomalon.omega_engine.operations.operations.dag.derivations_pg_prep --apply-schema --load-postgres --verify-postgres
```

### Taxonomy Generation & Validation (`anomalon/omega_engine/operations/operations/dag/taxonomy/`)

```sh
python3 -m anomalon.omega_engine.operations.operations.dag.taxonomy.catalogue generate
python3 -m anomalon.omega_engine.operations.operations.dag.taxonomy.catalogue check
python3 -m anomalon.omega_engine.operations.operations.dag.taxonomy.catalogue check --v2-root dag/v2
python3 -m unittest discover -s anomalon/omega_engine/operations/operations/dag/taxonomy -p "test_*.py"
```

### Sharded Store Migration, Custody Tools & E2E Suite (`anomalon/omega_engine/operations/operations/dag/`)

```sh
python3 -m anomalon.omega_engine.operations.operations.dag.v2_tools.migrate_v1_to_v2 --v1-path dag/derivation_dag.json --taxonomy-dir dag/taxonomy --out-dir dag/v2
python3 -m anomalon.omega_engine.operations.operations.dag.v2_tools.repair_evidence_paths
python3 -m anomalon.omega_engine.operations.operations.dag.v2_tools.rebuild_f2_replay_sources --check
pytest --basetemp=C:\Users\a343o\AppData\Local\Temp\pytest_dag_v2 -v anomalon/omega_engine/operations/operations/dag/test_derivation_layout.py anomalon/omega_engine/operations/operations/dag/test_clean_derivation_dag.py anomalon/omega_engine/operations/operations/dag/test_derivations_pg_prep.py
python3 -m unittest discover -s anomalon/omega_engine/operations/operations/dag/v2_tools -p "test_migrate*.py"
```

### Sovereign Rust Gates (`code/rust/`)

Start with the smallest scoped check matching the change:

```sh
# Verify sharded DAG v2 store (baseline vs. strict promotion mode)
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin dag_v2_gate -- verify --repo-root . --root dag/v2 --mode migrated-baseline --json
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin dag_v2_gate -- verify --repo-root . --root dag/v2 --mode strict --json

# Evaluate a staged ProposalV2 against strict rules without mutating the store
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin dag_v2_gate -- verify --repo-root . --root dag/v2 --proposal dag/v2/proposals/pending/caw-point-source-kernel-review.json --json

# Validate v1 DAG, terms ledger, and open-work queue
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin validate_derivation_dag
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin terms_ledger -- --check
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin next_owed -- --check
```

---

## 3. Atlas Custody & Static Reader Commands

```sh
# Compare working derivation sources against recorded Git blobs & 337 recovered hashes
python3 omega_engine_applications/omega_codex_apps/codex_search/atlas/verify_derivation_sources.py

# Rebuild top-level Atlas wall/map edition and offline ZIP (uses Python, Git, Playwright/Chromium, Inkscape)
python3 -B omega_engine_applications/omega_codex_apps/codex_search/atlas/refresh_wall_atlas.py --revision HEAD --zip omega-codex-wall-atlas.zip

# Build static thin-heatmap + 3-page pilot site from a committed revision (used by vercel.json)
python3 -m omega_engine_applications.omega_codex_apps.codex_search.atlas.build_reader_site --revision HEAD --out dist/derivation-atlas --site-root
```

---

## 4. Implementation Status & Remaining Obligations

This table summarizes the live repository and local PostgreSQL 19 state separately from open or unavailable host items:

| Area | Implemented & Verified Now | Open / Deferred Work |
|---|---|---|
| **Cleaned v1 & Sharded Store (`dag/v2/`)** | `4,802` nodes (`2,096` `DERIVED`, `2,696` `OWED`, `10` `IMAGINED`), `11,231` edges, `snapshot_seq: 50`, `APPROVED: 998`, `2,660` relocated artifact/inventory paths updated in `dag/derivation_dag.json`. | `66` historical/external artifact paths (`agda/*.agda`, retired `Archive/` paths, etc.) remain unresolved on disk; all `11,231` edges remain `LEGACY_UNATTESTED` (`terms_docs: 0`); `checks_g03` library compilation needs API alignment (`engine_wdp::obstruction`) in a separate Rust slice, while prebuilt `terms_ledger.exe` and `next_owed.exe` pass. |
| **Category-Theoretic PostgreSQL (`codex_derivations`)** | Deployed on PostgreSQL 19.0 (`vector 0.8.7`, `btree_gist 1.9`): `11,416` objects (`11,296` text + `120` binary), `63,123` sections, `4,802` claims, `11,231` `dag_morphism`, `10,854` `derivation_claim_morphism`, `1,308` relocations, `0` NULL columns, `COPY` ingest verified with `EXPLAIN (ANALYZE, BUFFERS)`. | Embedding vectors (`derivation_embedding` `vector(384)`) are ready via content-addressed HNSW and remain empty until an explicit embedding worker run; `5,584` legacy filenames retain canonical codes and slugs in DB rather than breaking disk references. |
| **Terms & Proof Obligations** | `120` `terms_catalog` entries, `terms_ledger.md`, `next_owed.md`, `derivation_layout check` passing across `44` top-level folders (`1,921` total folders, `11,416` files). | `1,352` open proof obligations and open catalog terms awaiting retirement receipts remain incremental work. |
| **Taxonomy & Subject Browse** | `4,802` classified claims (`4,433` statement-reviewed), `7` pluggable subject systems, `catalogue check` and `catalogue check --v2-root dag/v2` both pass (`DER-36` resolved). | Maintain reviews when claim prose edits land. |
| **`atlas/documentation/` & Vercel Reader** | All `25` files verified under `atlas/documentation/`; `build_reader_site.py --revision HEAD --site-root` succeeds (`index.html`, `edition.json`, `./atlas/`, `./pilot/`); `middleware.js` + `pinned_source_location.mjs` route `/dag/`, `/lean4/`, `/fm/`, `/code/`, and `/lean-toolchain`; `pilot_current_manifest.json` and `reading_guides/` refreshed. | `T7-CMP` human-reader comprehension study remains `NOT_RUN`; Playwright Chromium binary and `omega_engine_applications/omega_codex_apps/codex_reader/web/node_modules` are absent on this offline host. |
