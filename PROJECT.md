# Project: `code/rust` Hierarchical Inheritance Architecture & MUB Consolidation

> **Historical Note**: The previous Nov 2026 `PROJECT.md` (`fc35a20c31`, covering the retired `code/rust/src/` → flat `code/rust/` restructuring and WDP Wave 1–5 roadmap) has been superseded by this architectural restructuring specification; its git history remains preserved at `fc35a20c31`.

## Architecture

### Design Philosophy: Class-Based Inheritance Hierarchy in Rust Crates
`code/rust/` is structured as an **acyclic, class-based inheritance hierarchy** enforced at both the directory level and the Cargo/AST dependency level so neither humans nor LLMs can duplicate math/science primitives or invert layer boundaries:

- **Strict Inward Dependency Law**: Dependencies flow **strictly downward** (`Tier N -> Tier M` only for `M < N`, or within-tier only along explicit acyclic sub-tiers such as `math/derived -> math/base`). Upward dependencies, cross-directory `#[path = "..."]` module smuggling, and out-of-tree `[[test]]` inclusions are forbidden.
- **No Re-export Shims & Single Canonical Ownership**: Every foundational concept has **one** canonical base crate ("base class"). Higher layers inherit/import traits and concrete types from base crates rather than re-defining private `Rational`, `ExactRat`, `Interval`, `Cyc*`, `GaussianRat`, `EisensteinRat`, `Matrix`, `GF(2)`, `gcd_*`, `rref`, or `pyjson` types.
- **Sciences Build ON Math, Never Alongside**: `sciences/physics/`, `sciences/chemistry/`, `sciences/biology/`, `sciences/economics/`, and `sciences/machine_learning/` inherit from `math/` and `compute/`. Physics modules must not reside inside `core/`, `math/`, `compute/functional`, `domains/wdp`, or `platform/runtime`.
- **MUB Exclusivity Caveat (`code/rust/math/mub/`)**: Per the MUB placement requirement ("all MUB-related code will live only in `code\rust\math\MUB`"), **100% of MUB-specific Rust code** resides exclusively under `code/rust/math/mub/` (kept lowercase `mub/` per `.agents/AGENTS.md` lowercase/case-collision rules, `[workspace.lints.rust] non_snake_case = "deny"`, `reviewed_language_pairs.json`, and `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/inventory/check_dual_home_parity.py`, which matches Windows `code\rust\math\MUB` case-insensitively). Inside `code/rust/math/mub/`, clean subcrates separate pure Apache-2.0 parity code (`n6_cover/`, `math/`), core L1 MUB systems (`systems/`), and any higher-layer orchestration bridge (`runtime_bridge/`) so core MUB crates maintain zero upward dependencies. Shared algebraic prerequisites (`math/lie_theory/{heisenberg,weyl_operators}.rs`, `math/number_theory/cyclotomic*.rs`) remain in their base `math/` crates.

### Target 8-Tier Directory Hierarchy (`code/rust/`)

| Tier | Directory | Role ("Inheritance Metaphor") | Allowed Dependencies |
|---:|---|---|---|
| **0** | `code/rust/core/` | **Pure Systems Base Substrate**: constants, non-math kernel envelopes/JCS, pure DTOs (`ObstructionDiagnosticClass`, `ReplayHash`), pure policy predicates, contract registries/ownership ledgers, measurement/clocks, unified `wire_primitives`. Zero math/physics algorithms. | Stdlib / external non-domain crates, downward/acyclic within `core/` only |
| **1a** | `code/rust/math/` (Base Math) | **Foundational Math Base Classes**: `combinatorics`, `number_theory` (single owner of `Rational`/`ExactRat`, `Quadratic`, `Cyclotomic*`, `FiniteField`, `GF(2)`, `gcd_*`, `Interval`), `linear_algebra` (single owner of `BasicMatrix`, `ExactMatrix`, `RREF`, `Bareiss`, `SNF`, `CharPoly`, `TensorProjector`, `dot`), `homotopy_type_theory`, `category_theory`, `homology`, `information_theory`, `operad_theory` (pure math only). | Tier 0 (`core/`) + acyclic `math/` base crates |
| **1b** | `code/rust/math/` (Derived Math + `math/mub/`) | **Derived Math Specializations**: `higher_category_theory`, `fusion_categories`, `lie_theory`, `holonomy`, `sheaf_theory`, `finite_probability` (pure math only), and **exclusively all MUB math/systems** in `code/rust/math/mub/{n6_cover, math, systems}` (plus `runtime_bridge/` leaf). | Tier 0 (`core/`) + Tier 1a (`math/` base) + strictly acyclic Tier 1b |
| **2** | `code/rust/compute/` | **Computational Engines & Certifiers**: `functional/` ($\Phi_1..\Phi_4$, $\Gamma_2$, $\Xi$), `solvers/` (LP, network simplex, cohomology, spectral, graph, SAT + standalone `zed/`), `atpu/` (`omega_atpu`), `certifiers/` (moved from `core/`), `replay/` (moved from `core/`). | Tiers 0–1 |
| **3** | `code/rust/sciences/` | **Domain Sciences (Building ON Math & Compute)**: `physics/` (`quantum_physics/`, `relativity/`, `verification/` — zero MUB code), `chemistry/`, `biology/`, `economics/`, `machine_learning/`. | Tiers 0–2 (+ `chemistry -> physics`, `biology -> chemistry/physics`) |
| **4** | `code/rust/domains/` | **Mathematical & Programme Derivation Domains**: `wdp/`, `po/`, `presentation/`, `lggr/`, `cognitive_warfare/`, `auth_incompleteness/`, `genesis_tm/`, `divergence/`, `variety_fisher/`, `variety_graph/`, `code_manipulation/`. | Tiers 0–3 |
| **5** | `code/rust/platform/` | **Execution Runtime, Protocols & Device Hosts**: `protocol/` (unified immune system, `three_role_gate`, prompt civilization, operad canon/runtime, `operad_theory/{kernel,applications}`), `runtime/` (`pipelines`, `state`, `lifts`, `symbol_host_runtime`, `runtime/diagnostics`), `autop/`, `atpu_c5/` (hardware/device host above `autop`). | Tiers 0–4 |
| **6** | `code/rust/governance/` & `code/rust/tools/` | **Governance & Executable Architecture Enforcement**: `governance/` (contract verification + compiled `arch-gate` DAG/MUB/anti-duplication gate), `tools/` (`energy_slope_harness`, `first_things_review`, `der117_bridge`). | Tiers 0–5 |
| **7** | `code/rust/checks/` & `code/rust/tests/` | **Verification & Test Suites**: `checks/` (`checks_g01..g10`, `common`, `normal_forms` — inheriting `core`/`math` instead of cloning `pyjson`/math), `tests/` (unified workspace tests + `e2e_campaign/`, zero duplicate/orphan clones). | Tiers 0–6 |

*(Zero loose `.rs` files remain at `code/rust/` root: `lib.rs`, `build.rs`, `comparison_propagation.rs`, `reconstruction_certificate.rs`, `lggr_recovery.rs`, and `spine/` are dissolved into their canonical tier crates.)*

---

## Feature Inventory
Every Survey feature is assigned a milestone (`0` unassigned):

| # | Feature | Description | Milestone | Source |
|---|---------|-------------|-----------|--------|
| F01 | Cargo Cache & Baseline Health | Populate `/opt/cargo` crates.io cache once via `cargo fetch --locked` and record pre-refactor `cargo check` / `cargo test` baseline | M1 | Survey 2, Survey 3, Arch 1 |
| F02 | Inheritance Model Spec & Complete File Catalog | Authoritatively document the 8-tier class-based hierarchy, non-duplication model, lowercase `code/rust/math/mub/` specification, and complete `4,828`-file migration map in `code/rust/ARCHITECTURE.md` and subtree `README.md`s | M1 | User Request, Survey 1, Arch 1 |
| F03 | Executable Architecture, MUB & Anti-Duplication Gate | Implement compiled Rust `arch-gate` (in `governance/`) + repair `core/contracts/validate_architecture.rs` enforcing acyclic tier DAG, zero `#[path]` bypasses, MUB exclusivity in `code/rust/math/mub/`, zero private math/JSON primitive duplication, `[lints] workspace = true`, and `directory_moves.tsv` integrity | M1 (base) → M5 (strict 0-exception lock) | Survey 3, `.agents/AGENTS.md` |
| F04 | Tier 0 `core/` Purification & Twin Retirement | Consolidate `core/ooutwire_primitives` into `core/wire_primitives`, extract `alpha_projection_obstruction/` out of `core/`, break all L0 upward inversions (`types`, `policy`, `contracts`, `kernel`), relocate `certifiers`/`replay` to `compute/`, extract `meron_*` & `q_continuum` to `sciences/physics/` | M2 | Survey 1, Survey 2, MUB Deps 2 |
| F05 | Root `lib.rs` Dissolution & Root Cleanup | Dissolve root `code/rust/lib.rs` (`141` caller files) into canonical crates (`ExactRat` → `math/number_theory`, `information_theory` → own `math/` crate, `po`/`presentation` → `domains/`, `wdp` → `domains/wdp/`, `gauge_selection`/`supplements` → `sciences/physics/quantum_physics/`), remove root `.rs` & `spine/` shims | M2 | Survey 1, Survey 2, MUB Deps 2 |
| F06 | Tier 1 `math/` Base-Class Consolidation | Merge `math/algebraic_fields` duplicate linear-algebra modules into `math/linear_algebra` + consolidate unique field modules; retire `math/homology/tfqm/`; fix upward inversions in `homology`, `holonomy`, `sheaf_theory`; extract physics/PFP/LGGR/agent-runtime out of `math/` (`regge_exact`, `density`, `finite_probability` Bell/Born/Cabello, `information_theory` physics/LGGR, `operad_theory/{kernel,applications}`, `category_theory/density_matrix_functor`) | M2 | Survey 1, Survey 2, MUB Deps 2 |
| F07 | Exclusive MUB Consolidation (`code/rust/math/mub/`) | Consolidate all MUB code (`math/mub/{n6_cover,math,systems,runtime_bridge}`) from `quantum_physics/mub`, `representations/mub*`, `mub_configurations.rs`, `mub_feasibility_wall.rs`, `mub_cochain.rs`, MUB campaign routines, and `tests/mub/*`; trait-invert `engine_solvers`/`engine_certifiers`; preserve `mub_n6_cover` zero-float guard and `check_dual_home_parity.py`; update `mub_domain_ownership.rs` | M3 | User Request, Survey 1–3, MUB Deps 2 |
| F08 | Tier 2 `compute/` Layer Consolidation | Relocate `functional/`, `solvers/`, `atpu/omega_atpu`, `certifiers/`, `replay/` under `code/rust/compute/`; extract misplaced QM/AST/swarm modules (`operator_theory`, `born_probabilities`, `decoherence`, `quantum_gaps`, `solver_gauge_yang_mills`, `solver_quantum_lefschetz_thimble`, `empirical_presheaf`, `trichotomy::classify_exact`); replace private math primitives with `math/` imports | M4 | Survey 1, Survey 2, MUB Deps 2 |
| F09 | Tier 3 `sciences/` Layer Consolidation | Consolidate `sciences/{physics,chemistry,biology,economics,machine_learning}` strictly on `math/` + `compute/`; absorb `runtime/runtime/quantum/` unique QM + `stabilizer/` + `meron_*` + `regge_exact/` + `math/information_theory` physics + `finite_probability` Bell/Born/Cabello; fix `least_action_replay` and `gleason_checks` upward inversions; replace private `Q`/`Interval`/`Cyc*`/`Matrix`/`GF2`/`gcd` copies with `math/` base crates | M4 | User Request, Survey 1, Survey 2, MUB Deps 2 |
| F10 | Tier 4 `domains/` & Tier 5 `platform/` Consolidation | Relocate domain programmes (`wdp`, `po`, `presentation`, `lggr`, `cognitive_warfare`, `auth_incompleteness`, `genesis_tm`, `divergence`, `variety_fisher`, `variety_graph`, `code_manipulation`) under `code/rust/domains/` and runtime/protocols (`protocol`, `runtime`, `autop`, `atpu_c5*`) under `code/rust/platform/`; unify dual immune crates; isolate `runtime/diagnostics/`; move `three_role_gate` & `atpu_c5*`; replace `wdp`/`po`/`lggr`/`platform` private math copies with `math/` | M5 | Survey 1, Survey 2, MUB Deps 2 |
| F11 | Tier 6–7 `checks/`, `tests/` & Workspace Hygiene | Eliminate `checks/` private `pyjson`/`Q`/`Interval`/`Matrix` clones in favor of `core/` & `math/` base crates; eliminate `#[path]` escapes into `dag/derivations/`; collapse orphan test manifests & duplicate SHA-256 test files (`tests/` vs `tests/tfqm_*` vs `checks/normal_forms`); add `[lints] workspace = true` across all workspace crates; clean up redundant lockfiles | M5 | Survey 1, Survey 2, Survey 3 |
| F12 | Repo-Wide Consumers, Governance Records & Strict Gate | Update `code/rust/math/directory_moves.tsv` (1-hop non-overlapping), migrate `governance/rust/records/` & `governance/baseline.json` / `policy.json`, update `anomalon/omega_engine/operations/operations/cicd/gates.toml`, `omega_engine_applications/omega_codex_apps/codex_{reader,search}`, `atlas/papers/007.../zed_witnessed_pairs`, `code/rust/tests/e2e_campaign/`, `checks_g03`/`checks_g07`, and enforce zero-exception `arch-gate` + full `--workspace` build/test/clippy | M5 | Survey 2, Survey 3, Arch 1 |
| F13 | Master E2E Suite (Tiers 1–4), Tier 5 Hardening & Victory Audit | Independently verify 100% E2E pass across Tiers 1–4 (`TEST_READY.md`), execute Challenger-initiated Tier 5 adversarial hardening, and pass final independent Victory Audit | M6 | Project Pattern |

---

## Milestones

| # | Name | Scope | Dependencies | Status |
|---|---|---|---|---|
| **M1** | Env Unblock, Architecture Model & Executable Gate Foundation | F01, F02, F03 (base gate) | none | IN_PROGRESS (M1.1 baseline/docs/inventory complete; M1.2 `arch-gate` next) |
| **M2** | Tier 0 `core/` Purification, Root `lib.rs` Dissolution & Tier 1 `math/` Consolidation | F04, F05, F06 | M1 | PLANNED |
| **M3** | Exclusive MUB Consolidation into `code/rust/math/mub/` | F07 | M2 | PLANNED |
| **M4** | Tier 2 `compute/` & Tier 3 `sciences/` Layer Consolidation | F08, F09 | M3 | PLANNED |
| **M5** | Tier 4–7 (`domains/`, `platform/`, `checks/`, `tests/`), Consumers, Records & Strict Gate Lock | F03 (strict), F10, F11, F12 | M4 | PLANNED |
| **M6** | Final Milestone: E2E Tiers 1–4 Pass, Tier 5 Adversarial Hardening & Victory Audit | F13 | M5 + `TEST_READY.md` | PLANNED |
| **E2E** | Parallel E2E Testing Track (`E2E Testing Orchestrator`) | Design & build opaque-box Tier 1–4 E2E suite in `tests/` / verification harness → `TEST_INFRA.md` + `TEST_READY.md` | `PROJECT.md` (now) | IN_PROGRESS (E2E-M1 harness & 27 self-checks complete; E2E-M2..M4 next) |

---

## Interface Contracts

### 1. Tier Dependency & Inheritance Contract (`arch-gate` Enforced)
- Every crate in `code/rust/Cargo.toml` belongs to exactly one Tier (`0`..`7`) determined by its filesystem path under `code/rust/`.
- No crate in Tier `T` may declare a `[dependencies]` or `[dev-dependencies]` edge to any crate in Tier `U > T` (unless explicitly in `[dev-dependencies]` ONLY? No — even tests in Tier `T` must NOT invert Tier `T` crates; cross-tier integration tests belong in Tier 7 `code/rust/tests/` or `math/mub/runtime_bridge`!).
- Within Tier 1 (`math/`), dependencies form a strict DAG (`L1a` base crates → `L1b` derived crates); `math/number_theory`, `math/linear_algebra`, and `math/combinatorics` may never depend upward on `math/mub`, `math/homology`, `math/holonomy`, `math/sheaf_theory`, `math/lie_theory`, or `math/higher_category_theory`.
- Zero cross-directory `#[path = "..."]` or `include!("..")` escapes across crate boundaries or outside `code/rust/`.

### 2. MUB Exclusivity & Apache-2.0 Parity Contract (`code/rust/math/mub/`)
- **Physical Containment**: Every MUB-specific `.rs` module, struct, solver, wall, cochain, and test in `code/rust/` lives exclusively under `code/rust/math/mub/`:
  - `code/rust/math/mub/n6_cover/` (`mub_n6_cover`, `Apache-2.0`, `0` workspace deps, `#![forbid(unsafe_code)]`, `#![deny(clippy::float_arithmetic)]`, zero-float/zero-Unix source scan test intact)
  - `code/rust/math/mub/math/` (`omega_mub_math`, `Apache-2.0`, deps strictly `engine_combinatorics` & `engine_number_theory`, synced by `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/inventory/check_dual_home_parity.py`)
  - `code/rust/math/mub/systems/` (`omega_mub`, L1 MUB systems, representations, feasibility wall, MUB tests/campaigns; depends strictly on `core/` + `math/` only; solver/certifier integrations use trait objects/callbacks defined in `omega_mub`)
  - `code/rust/math/mub/runtime_bridge/` (`omega_mub_bridge`, leaf adapter holding `runtime_adapter`, `deep_run`, `mub_cochain`, `python` PyO3 bindings; physically inside `code/rust/math/mub/`, classified at bridge tier `L5` so `math/mub/{n6_cover,math,systems}` have zero upward dependencies).
- **Contract Ownership**: `code/rust/core/contracts/mub_domain_ownership.rs` maps MUB ownership cleanly to `omega_mub` / `omega_mub_math` / `mub_n6_cover` / `omega_mub_bridge` without stale paths.

### 3. Single-Owner Canonical Primitives Contract (Non-Duplication)
- `ExactRat` / `Rational` / `Quadratic` / `Cyclotomic*` (`GaussianRat`, `EisensteinRat`, `Cyc*`) / `GF(2)` / `gcd_*` / `Interval`: canonical definitions in `math/number_theory` (with pure `core/kernel` non-domain envelope only if needed; zero duplicate copies in `checks/`, `domains/`, `sciences/`, `compute/`, `platform/`).
- `BasicMatrix` / `ExactMatrix` / `RationalMatrix` / `RREF` / `Bareiss` / `SmithNormalForm` / `dot`: canonical definitions in `math/linear_algebra`.
- `SimplicialComplex` / `ChainComplex` / `CochainComplex`: canonical definitions in `math/homology`.
- `pyjson` / strict JCS JSON subset: canonical definition in `core/` (or shared `codex_check_common` for Python-test compatibility, NOT copy-pasted across `checks_g02..g10`).

### 4. Relocation & Preservation Contract
- Every moved directory is recorded 1-hop non-overlapping in `code/rust/math/directory_moves.tsv` (`!new.startswith(old + "/") && !old.startswith(new + "/")`).
- Pinned historical receipts (`anomalon/omega_engine/operations/operations/cicd/receipts/**`, `dag/derivations/**/lean_receipts/`, `experiments/pfp/`, `experiments/chalmers/`, `atlas/papers/000..006`, `governance/rust/{retired,history,manifests}/`, `code/rust/tests/mub/artifacts/*.json`) MUST NOT be deleted or mutated.
- Live path consumers (`anomalon/omega_engine/operations/operations/cicd/gates.toml`, `governance/rust/records/`, `governance/{policy,baseline}.json`, `omega_engine_applications/omega_codex_apps/codex_{reader,search}`, `atlas/papers/007.../zed_witnessed_pairs`, `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/inventory/check_dual_home_parity.py`, `code/rust/tests/e2e_campaign/`, `code/rust/checks/`) must be updated synchronously and verified.

---

## Code Layout (Target)
```
code/rust/
├── Cargo.toml                  # Single unified workspace + [workspace.lints] inherited by all crates
├── Cargo.lock
├── ARCHITECTURE.md             # Authoritative 8-tier inheritance model & full file mapping
├── core/                       # Tier 0: constants, kernel, types, policy, contracts, measurement, wire_primitives
├── math/                       # Tier 1: combinatorics, number_theory, linear_algebra, homotopy_type_theory,
│   │                           #         category_theory, homology, information_theory, operad_theory,
│   │                           #         higher_category_theory, fusion_categories, lie_theory, holonomy,
│   │                           #         sheaf_theory, finite_probability, directory_moves.tsv,
│   └── mub/                    #         EXCLUSIVELY ALL MUB CODE: n6_cover/, math/, systems/, runtime_bridge/
├── compute/                    # Tier 2: functional/, solvers/ (incl. zed/), atpu/, certifiers/, replay/
├── sciences/                   # Tier 3: physics/ (quantum_physics/, relativity/, verification/),
│                               #         chemistry/, biology/, economics/, machine_learning/
├── domains/                    # Tier 4: wdp/, po/, presentation/, lggr/, cognitive_warfare/,
│                               #         auth_incompleteness/, genesis_tm/, divergence/,
│                               #         variety_fisher/, variety_graph/, code_manipulation/
├── platform/                   # Tier 5: protocol/, runtime/, autop/, atpu_c5/
├── governance/                 # Tier 6: governance-check + arch-gate + clippy.toml
├── tools/                      # Tier 6: energy_slope_harness/, first_things_review/, der117_bridge/
├── checks/                     # Tier 7: checks_g01..g10, common, normal_forms
└── tests/                      # Tier 7: workspace integration/e2e suites + e2e_campaign/
```
