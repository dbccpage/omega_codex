# Omega Codex Reader — Clean Architecture Specification

## 1. Dependency Rule

Both subsystems inside `omega_engine_applications/omega_codex_apps/codex_reader/` enforce strict inward dependencies:

- **Ingest (`omega_engine_applications/omega_codex_apps/codex_reader/ingest/`):**
  `entrypoints -> use_cases -> domain <- infrastructure`
  - `domain/` uses Python standard library primitives only (`dataclasses`, `typing`, `enum`). Zero imports from `infrastructure`, `entrypoints`, `psycopg`, `yaml`, or `subprocess`.
  - `use_cases/` orchestrates domain services and repository/source ports only.
  - `infrastructure/` implements `GitSourcePort`, `SnapshotRepositoryPort`, `BlobStorePort`, and ACL parsers.
  - `entrypoints/` is the sole composition root.
  - All domain and use-case operations return `Result[T, ReaderError]` (`Ok` / `Err`); no exception-driven business control flow.
  - Enforced by executable AST fitness test: `ingest/tests/unit/test_architecture_boundaries.py`.

- **Web (`omega_engine_applications/omega_codex_apps/codex_reader/web/src/`):**
  `app -> presentation -> application -> domain <- infrastructure`
  - `src/domain/` contains pure TypeScript models, `ObligationStatusPolicy`, `Result<T, AppError>`, and read-model ports (`CatalogQueryPort`, `SourceBlobPort`, `AuthPort`, `PreferencesPort`). Zero imports from React, Supabase, ECharts, or `infrastructure`.
  - `src/application/` contains thin query use cases depending only on `src/domain/`.
  - `src/infrastructure/` implements ports using Supabase JS (production) or the local preview bundle adapter (explicit dev preview only).
  - `src/presentation/` renders views and charts using application query hooks injected through React Context from `src/app/compositionRoot.ts`. Zero `@supabase/supabase-js` imports in `src/presentation/`.
  - Enforced by ESLint `no-restricted-imports` rules in `web/eslint.config.js`.

## 2. Absorption of All 24 Loose `atlas/` Files

| Group | Files (24 total) | Ingest Handling | Retirement Policy |
|---|---|---|---|
| **A: Offline HTML & Wall Posters (9)** | `reconstruction_map.html`, `derivation_files.html`, `reconstruction_map.svg`, `reconstruction_wall.{svg,pdf}`, `reconstruction_information_wall.{svg,pdf}`, `reconstruction_succession_wall.{svg,pdf}` | Superseded by `/read/:rung`, `/files`, and `/wall` interactive pan/zoom viewer + PDF download links | Keep intact until web parity sign-off; retire in a separate explicit PR |
| **B: Tabular Exports (8)** | `derivation_files.tsv`, `reconstruction_steps.tsv`, `reconstruction_open.tsv`, `reconstruction_floor.tsv`, `reconstruction_distinction.tsv`, `reconstruction_succession.tsv`, `reconstruction_information.tsv`, `reconstruction_tfqm.tsv` | Ingested into `codex_reader.*` tables (`files`, `reading_steps`, `open_obligations`, `rung_micro_steps`, `tfqm_records`); `verify-parity` checks computed DAG/spine projections against TSVs | Keep intact until parity verified; optional CLI export replaces Chromium-click script |
| **C: Canonical Monograph, Crosswalk & Custody (7)** | `atlas_claim_map.yaml`, `atlas.md`, `atlas_claim_ledger.md`, `atlas_change_log.md`, `PROVENANCE.json`, `tfqm_migration.md`, `README.md` | Indexed into `claim_map_links`, `atlas_passages`, `atlas_sections`, `changelog_entries`, `provenance_entries`, and `/tfqm` + `/about` views | **Keep on disk** — `checks_g03` (40+ refs) and `verify.py` read these paths directly |

## 3. Recommended `anomalon/omega_engine/operations/operations/cicd/gates.toml` Registration

When landing `omega_engine_applications/omega_codex_apps/codex_reader/` onto `main`, register these path-scoped gates in `anomalon/omega_engine/operations/operations/cicd/gates.toml`:

```toml
[[gate]]
id = "codex_reader_ingest"
disposition = "REQUIRED"
run = ["py", "-3.12", "-m", "pytest", "omega_engine_applications/omega_codex_apps/codex_reader/ingest/tests", "-q"]
paths = ["omega_engine_applications/omega_codex_apps/codex_reader/ingest/**", "omega_engine_applications/omega_codex_apps/codex_reader/sql/**"]
timeout = 300
why = "Verify Clean Architecture inward boundaries, ACL parsers for all 15 DAG artifact keys, obligation status classification, and mutation controls."

[[gate]]
id = "codex_reader_web"
disposition = "REQUIRED"
run = ["npm", "--prefix", "omega_engine_applications/omega_codex_apps/codex_reader/web", "run", "verify"]
paths = ["omega_engine_applications/omega_codex_apps/codex_reader/web/**"]
timeout = 300
why = "Enforce ESLint Clean Architecture layer fences, TypeScript strict checking, Vitest unit tests, and production Vite bundle build."
```
