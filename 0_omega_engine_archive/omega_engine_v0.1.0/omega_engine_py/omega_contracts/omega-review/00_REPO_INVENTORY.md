# Omega First-Principles Review: Repository Inventory

Date: 2026-06-21
Branch: `omega-first-principles-review`
Scope: repository root `C:\Users\a343o\source\repos\anomalon`

> [!NOTE]
> **2026-07-16 path note:** this is a dated inventory. References to
> `omega_engine/research/published/9999_Q/` and `Paper993_*`-style tower names
> reflect the layout read during the review. Current GTOC/Q paper anchors are
> under `omega_engine/general_theory_of_obstruction_calculus/papers/`.

## Executive Inventory

This repository is not a single Rust project. It is a mixed research and product workspace whose current center is `omega_engine`, with Rust crates, a Lean 4 proof project, generated encyclopedia/ledger material, published-paper folders, product prototypes, and many historical or generated documents.

Evidence:

- `CLAUDE.md:7-9` describes the project as an `omega_core` centered platform with Rust, Lean, and products.
- `CLAUDE.md:19` declares `omega_engine/research/encyclopedia/` the single source of truth for tower mathematics.
- `omega_engine/Cargo.toml:148-203` declares the current Rust workspace members.
- `omega_engine/lean4/lakefile.lean:11-16`, `80-81`, `104-130`, `174-207` declare the Lean libraries and proof targets.
- `omega_engine/research/encyclopedia/readme.md:3-19` says the encyclopedia is canonical and controls spine-origin mathematics.

Important mismatch: `CLAUDE.md:9` and `CLAUDE.md:54` state "29 crates / 34 workspace members"; live `cargo metadata --no-deps --format-version 1` from `omega_engine` returned 52 packages and 52 workspace members. Treat the Cargo metadata and `Cargo.toml` as current, and the prose count as stale.

## Top-Level Directories

Likely central:

- `omega_engine/` - main Rust, Lean, research, and product workspace.
- `docs/` - repo-level design/security/superpower docs.
- `reviews/` - prior adversarial/total reviews of the system.
- `ooutwire_library/` - external/reference PDFs and invariant-system artifacts.
- `sprints/` - sprint planning and completion records.
- `scripts/` - repo scripts.

Likely peripheral or context-specific:

- `job_hunt/`, `content_russian/` - user/content artifacts, not core mathematical authority.
- `omega_engine_majorana/`, `omega_engine_testing/` - sibling/prototype/test surfaces; useful but not the primary workspace declared by Cargo.

Generated/cache/tooling:

- `.git/`, `.github/`, `.cargo/`, `.venv/`, `__pycache__/`, `.pytest_cache/`, `.ruff_cache/`, `.mypy_cache/`, `omega_engine/target/`.

## Rust Workspace

`cargo metadata --no-deps --format-version 1` at `omega_engine` returned:

- packages: 52
- workspace members: 52
- default members: 1
- bins present in: `anomalon_councils`, `mub`, `omega_api`, `omega_business_contracts`, `omega_business_plan_analyzer`, `omega_contracts`, `omega_id_run`, `omega_mub`, `omega_proofer`, `omega_rip_papers`, `omega_sweeper`, `omega_sweeper_fast`, `omega_symbol_game`.

The declared workspace list is in `omega_engine/Cargo.toml:148-203`.

Likely core crates:

- `omega_types` - shared authority, descent, residual, and type definitions.
- `omega_functional` - exact finite obstruction trichotomy; see `omega_engine/crates/omega_functional/src/trichotomy.rs:14-22`.
- `omega_homological` - cohomology/trichotomy witness code.
- `omega_certifiers` - checked-packet and certificate paths.
- `omega_sweep_kernel` - packet validation, routing, and terminalization; see `omega_engine/crates/omega_sweep_kernel/src/terminalize.rs:1-20`.
- `omega_epk` - evaluated path kernel diagnostics; explicitly diagnostic-only at `omega_engine/crates/omega_epk/src/ledger.rs:1-22`.
- `omega_prompt_packets` - raw-text-free prompt packet hashing; see `omega_engine/crates/omega_prompt_packets/src/core.rs:1-8`.
- `omega_business_plan_analyzer` - product wedge for obstruction audits over business-plan text; see `omega_engine/crates/omega_business_plan_analyzer/src/lib.rs:1-15`.

## Lean Project

The Lean project is under `omega_engine/lean4`. Current inventory:

- Lean files counted by command: 9,793 under `omega_engine/lean4`.
- `lakefile.lean` declares 43 `lean_lib` targets.
- Core Lean ownership is split across paper/programme targets and Rust-mirrored crate targets in `lakefile.lean`; the former `OmegaCore` and `OmegaCosmology` catch-alls have been retired.
- Quantum library: `QM` (`lakefile.lean:80-81`).
- GT layer libraries: `PaperGT000`, `PaperGT001`, `PaperGT002`, `PaperGT003`, `PaperGT004`, `PaperGT005`, `PaperGT006` (`lakefile.lean:104-145`).
- Frontier/Q library: `Paper_Q` (`lakefile.lean:174-185`).
- Meron/FSP libraries: `PaperQF004` and `PaperQF005` (`lakefile.lean:193-207`).

The active primitive kernel is owned directly by the `PrimitiveAxiomatics` target. The concrete primitive definition is at `omega_engine/lean4/002_finite_obstruction_calculus/000_primitive_axiomatics/OmegaCosmology/Primitives/PrimitiveDifference.lean:13-18`.

## Research, Papers, and Ledgers

Central published folders:

- `omega_engine/research/published/002_finite_obstruction_calculus/000_primitive_axiomatics/`
- `omega_engine/research/published/004_local_green_global_red_i_evaluated_path_kernels_for_composed_agent_reliability/`
- `omega_engine/research/published/003_regime_convergence_in_self_revising_discovery_systems_a_finite_obstruction_calculus_formulation/`
- `omega_engine/research/published/001_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/`
- `omega_engine/research/published/006_shadows_of_infinity_and_large_language_models/`
- `omega_engine/research/published/004_the_meron_sign_problem_and_primitive_difference_ascent/`
- `omega_engine/research/published/005_the_problem_of_the_fermion_sign/`
- `omega_engine/research/published/9999_Q/`
- `omega_engine/research/published/qm/`

The encyclopedia is the current mathematical registry, not optional prose. Its charter states "one mathematical statement, one file, one ID, one controlling copy" at `omega_engine/research/encyclopedia/readme.md:16-19`, and says line-number citations should not be the canonical mathematical identity mechanism (`readme.md:52-53`). For this review I still cite line numbers because the task asks for evidence locations.

## Data and Generated Artifacts

The repo contains many generated JSON/NDJSON/YAML artifacts, certificate files, and library views under `omega_engine/research/encyclopedia/library/` and `omega_engine/research/published/*/meron_solution/`. These should be treated as evidence only when tied to a verifier and current manifest.

Current worktree warning: while this review was running, `git status -sb` showed many existing modified/deleted encyclopedia generated files and an untracked `omega_engine/research/proof_ledger_20260621.md`. This review did not modify those files and does not use them as fresh authority.

## Safe Commands Run For Inventory

- `Get-Content` on the pasted goal file.
- `git status -sb`
- `git worktree list`
- `git checkout -b omega-first-principles-review`
- `Get-ChildItem -Force`
- `rg --files -g '*.rs' -g '*.md' -g '*.tex' -g '*.pdf' -g '*.toml'`
- `cargo metadata --no-deps --format-version 1` at repo root, which failed because root has no `Cargo.toml`.
- `cargo metadata --no-deps --format-version 1` under `omega_engine`, which succeeded.
- `rg -n` searches for difference, obstruction, descent, terminal, residual, witness, claim, Q-continuum, continuum, Omega, primitive, authority, repair, ledger, finite.

## Likely Core Artifacts

1. `omega_engine/lean4/002_finite_obstruction_calculus/000_primitive_axiomatics/OmegaCosmology/Primitives/PrimitiveDifference.lean`
   Primitive difference, zero relation, residual quotient, quotient factorization.

2. `omega_engine/lean4/006_ai_evaluation/006_local_green_global_red_iii_epk_generalized/OmegaCosmology/Primitives/PrimitiveObstructionPipeline.lean`
   Raw `Phi`/`Gamma` descent into a finite three-way obstruction classifier.

3. `omega_engine/crates/omega_functional/src/trichotomy.rs`
   Exact Rust trichotomy from finite rational `Phi_1`/`Gamma_2` evidence.

4. `omega_engine/crates/omega_types/src/authority.rs`
   Rust authority firewall with sealed `DescentWitness`, `IsAuth`, and `CertifiedAuthority`.

5. `omega_engine/crates/omega_sweep_kernel/src/terminalize.rs`
   Product-internal terminalization lane. Important: it explicitly says its `Certificate` stamp is evidence-only, not an Omega authority artifact (`terminalize.rs:19-20`).

6. `omega_engine/crates/omega_epk/src/ledger.rs`
   Diagnostic residual ledger that always maps to no authority.

7. `omega_engine/research/encyclopedia/registry.md` and `indexes/ledgers/`
   Current canonical registry and generated ledger views.

8. `omega_engine/research/published/000.../000_primitive_axiomatics_claim_ledger.md`
   Scope and claim-status ledger for the finite degree-1 core.

9. `omega_engine/research/published/9999_Q/`
   Frontier/Q quarantine protocol, currently not an authority layer.

10. `omega_engine/crates/omega_business_plan_analyzer/`
    Strongest immediate product wedge: paste text or business plan to obstruction packet/report.
