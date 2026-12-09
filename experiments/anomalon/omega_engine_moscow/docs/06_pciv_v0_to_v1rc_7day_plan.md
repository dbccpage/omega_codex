# Detailed 7-Day Plan: `experiments/pfp/pciv/` `v0.0` -> `v1.0RC`

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Status:** `PROPOSED` (awaiting human review — no execution started).  
**Terms (`holds_on`):** Maps all 11 progressive levels of [`010_oepciv/levels/README.md`](../../../education/9_omega_engine_documentation/010_oepciv/levels/README.md) (`Level 00`–`Level 10`) and normal forms [`nf_01`](../../../education/9_omega_engine_documentation/010_oepciv/normal_forms/nf_01_prompt_society_and_civilization.md)–[`nf_03`](../../../education/9_omega_engine_documentation/010_oepciv/normal_forms/nf_03_run_u_cemetery_and_antibody_gate.md) into daily verifiable deliverables under `experiments/pfp/pciv/`. Every daily step closes only when standalone `lean` (`4.33.0`), zero-float Python `unittest`, offline Rust `cargo test` + `clippy`, and `parity_vectors.json` parity pass.

---

## 1. Seven-Day Progression (`v0.0` -> `v1.0RC`)

### Day 1 — `v0.0` Core Kernel Baseline (`experiments/pfp/pciv/`)
- **Objective:** Launch the 8-seat `/swarm` (upon human approval) to build the foundational tri-language PCiv kernel and documentation under `experiments/pfp/pciv/`.
- **Deliverables:**
  - Folder structure: `paper.md`, `paper_claim_ledger.md`, `README.md`, `docs/{00_source_map_and_reconciliation.md, 01_architecture_v0.md, 02_roadmap_v0_to_v1rc.md}`, `lean4/PfpPciv.lean`, `code/pfp_pciv/`, `code/tests/`, `code/rust/`.
  - Lean `4.33.0` (`import Init` only): content-addressed genome vs occurrence carriers, Two-Graph Separation, canalized span preservation, hop-bounded `(1/2)^d` retro-inheritance (`d <= 10`), exact Pareto strict partial order + zero-pass exclusion, order-independent forward causal taint, largest-remainder reserve conservation, and `AuthorityEffect.none`.
  - Zero-float Python (`Fraction`/`int`) + zero-dep offline Rust (`Ratio { num: i64, den: u64 }`, `#![forbid(unsafe_code)]`) passing shared `parity_vectors.json`.
  - Complete `paper.md` + `paper_claim_ledger.md` (`PCIV-01`–`PCIV-NN`) verified by all 6 independent verifier gates.
- **Falsifier / Exit Check:** Standalone `lean` (`0` `sorry`/custom axioms), Python `unittest` + zero-float AST scan, Rust `cargo test --offline` + `clippy` + zero-`f32`/`f64` scan, and byte-identical `parity_vectors.json`.

### Day 2 — Content-Addressed Genomes, Two-Graph Lineage & Canalized Forge (Levels 00–02)
- **Primary Sources:** `pfp@7f3eb7d1:pciv/domain/{models.py,causal_witness.py}`, `anomalon@98fca6ef:omega_engine_prompt_civilization/tests/unit/test_inheritance_edges_witnessed.py`, `omega_prompt_civilization/src/{record.rs,genealogy.rs,forge.rs}`.
- **Deliverables:**
  - Strict separation of immutable `PromptGenome` vs `ExecutionOccurrence` (`F-GENOME-02`: re-running unchanged bytes adds an occurrence, never a duplicate genome).
  - `SealedCausalWitness`-gated `InheritanceDAG` (`DirectMutation`, `Repair`, `Retry`) isolated from `ReferenceGraph` (`RetrievedPrecedent`, `F-LINEAGE-01`).
  - Canalized protected-span `Forge` rejecting mutations touching protected type contracts, claim-hygiene rules, or system boundaries (`F-BIO-03`, `F-PROMPT-03`).
  - Optional read-only replay adapter verifying real lineage extracted from [`experiments/pfp_data/`](../pfp_data/owe_200.md) (`prompt_1` -> `prompt_1a`/`retry_1` -> `seed_01` -> `seed_02` -> `seed_03`).
- **Falsifier / Exit Check:** Unwitnessed edge or cycle returns `UNWITNESSED_EDGE`/`CYCLE_DETECTED`; mutating one byte inside a protected span returns `CANALIZED_SPAN_VIOLATION`; adding precedent citations never changes inheritance ancestry.

### Day 3 — Lamarckian Retro-Inheritance, Socratic Elenchus & Run-U Cemetery (Level 03 & `nf_03`)
- **Primary Sources:** `pfp@7f3eb7d1:pciv/domain/{lamarckian.py,elenchus.py}`, `pfp@7f3eb7d1:pciv/tests/integration/test_run_u_cemetery_blocking_loop.py`, `anomalon@98fca6ef:omega_engine_prompt_civilization/tests/unit/test_socratic_elenchus_stress.py`, `010_oepciv/normal_forms/nf_03_run_u_cemetery_and_antibody_gate.md`.
- **Deliverables:**
  - Exact shortest-path hop-distance calculator on the Inheritance DAG enforcing `d <= 10`, exact rational `(1/2)^d` attenuation, and strict no-relay-reset (`F-IMMUNE-09..10`).
  - Autophagous **Run-U Cemetery** interring falsified prompts/mutations with exact counterexample witnesses (`nf_03`) and blocking re-proposal of equivalent failed hypotheses before Act IV execution.
  - Socratic `elenchus` / hypothesis-refutation records bound to exact failure witnesses (`test_socratic_elenchus_stress.py` parity).
- **Falsifier / Exit Check:** Relaying a retro-inherited packet across intermediate nodes never resets hop count `d`; an interred cemetery entry is blocked prior to dispatch; `d > 10` attenuates to zero / stops propagating.

### Day 4 — Exact Rational Multi-Objective Pareto & Certified Inverse Lineage PageRank (Levels 04–05)
- **Primary Sources:** `pfp@7f3eb7d1:pfp_core/civilization.py`, `pfp@7f3eb7d1:pciv/use_cases/{fitness.py,rank.py}`, `omega_prompt_civilization/src/{fitness.rs,rank.rs,rank_port.rs}`.
- **Deliverables:**
  - Unified exact-rational Pareto selector (`2`-axis `(correctness, cost)` and `4`-axis `(pass_rate, spent_microusd, total_tokens, wall_ms)`) counting failed and refused runs in `pass_rate` denominators, demoting zero-pass arms (`passes == 0`), and demoting baseline-dominated arms (`F-SELECT-01..03`).
  - Exact rational **Inverse Lineage PageRank** solver (`core.spectral.pagerank.v2` parity, transport parameter `q_c`, exact linear/power fixed-point residual certificate over `Q` with zero floats, `F-RANK-01..03`) restricted strictly to inspection-budget ranking (`AuthorityEffect: None`).
- **Falsifier / Exit Check:** An arm with `0` passes and `0` token cost cannot enter `Front`; adding `ReferenceGraph` precedent edges leaves Inverse Lineage PageRank values bit-for-bit identical; tampered PageRank vector fails the fixed-point residual verifier.

### Day 5 — Precedent Retrieval, Individual Evaporation & Ecological Reserves (Levels 06–07)
- **Primary Sources:** `pfp@7f3eb7d1:pciv/use_cases/{forge.py,research_selection.py}`, `omega_prompt_civilization/src/{matching.rs,ecology.rs}`, `levels/level_06` & `levels/level_07`.
- **Deliverables:**
  - Lexicographic precedent matching with per-reuse epoch half-life evaporation (`F-BIO-04`): reusing one precedent ages only its individual score and never rejuvenates unused entries.
  - Exact largest-remainder **Ecological Reserves** allocator partitioning working quota across disjoint `Front`, `Unmeasured`, and `Baseline` reserves under explicit presets (`LEVEL07_60_25_15` = `3/5, 1/4, 3/20`; `PFP_CORE_60_30_10` = `3/5, 3/10, 1/10`, `F-BIO-05`).
- **Falsifier / Exit Check:** Largest-remainder sum equals total quota for all integer capacities `>= 0`; intersecting `Front`, `Unmeasured`, and `Baseline` sets is empty; reusing precedent `A` never boosts stale precedent `B`.

### Day 6 — Forward Causal Taint, Durable Event Log & `operads/`/`eis/` Seams (Levels 08–09)
- **Primary Sources:** `pfp@7f3eb7d1:pfp_core/civilization.py`, `pfp@7f3eb7d1:pciv/use_cases/custody.py`, `anomalon@98fca6ef:omega_engine_prompt_civilization/tests/unit/{test_journal_head_anchor.py,test_adversarial_m3_persistence_lineage.py}`, `omega_prompt_civilization/src/evidence.rs`.
- **Deliverables:**
  - Order-independent forward causal taint least-fixed-point engine vs global rule custody disarming (`F-RES-07..11`), verified invariant under edge-insertion permutations.
  - Append-only durable `event_log.jsonl` + CAS store with producer-minted deterministic IDs, independent `payload_sha256`, head-anchor integrity (`(total_events, last_digest)`), and zero-provider-call crash replay (`F-EVT-01..05`).
  - Live `PROPOSED`-only candidate emission seam into [`experiments/pfp/operads/`](../operads/README.md) and fail-closed immune screening seam into [`experiments/pfp/eis/`](../eis/README.md).
- **Falsifier / Exit Check:** Permuting edge insertion order produces identical tainted sets; truncating `event_log.jsonl` tail breaks head-anchor verification; replaying an event log executes zero external dispatches; any `PROMOTED` candidate tag refuses with `AUTHORITY_VIOLATION`.

### Day 7 — Level 10 Boundaries, `v1.0RC` Freeze & Human Sign-Off ADR
- **Deliverables:**
  - Explicit `NONCLAIM` / `v0.2` frontier gate documenting Level 10 homologous crossover, multi-island migration, and `FROZEN` anchors (recording why naive crossover causes immunity-conflict leakage unless guarded).
  - Single offline replay script (`experiments/pfp/pciv/code/tests/run_v1rc_replay.py`) verifying:
    1. Standalone `lean` (`4.33.0`) + axiom/sorry/Mathlib audit across all `pciv/lean4/*.lean` modules.
    2. Python `unittest` suite + AST zero-float / zero-assert / zero-legacy-import scan.
    3. Standalone Rust `cargo test --offline` + `cargo clippy --offline -- -D warnings` + zero-`f32`/`f64` scan.
    4. Full `parity_vectors.json` verification and claim-hygiene / relative-link check across `experiments/pfp/pciv/`.
  - Synced `experiments/pfp/pciv/{README.md, paper.md, paper_claim_ledger.md}` and `experiments/pfp/pciv/docs/03_v1rc_signoff_adr.md` (`AuthorityEffect: None`) listing candidate modules for explicit human promotion review (no automatic DAG or workspace mutations).
- **Falsifier / Exit Check:** Double-run offline replay passes deterministically with zero warnings, zero floats, zero `sorry`/custom Lean axioms, and clean `git status` outside `experiments/pfp/`.

---

## 2. Hard Promotion Gates & Re-Plan Triggers

- **Zero promotion before human review:** Nothing leaves `experiments/pfp/pciv/` into `dag/derivation_dag.json`, root `lean4/`, or root `code/rust/Cargo.toml` without explicit human ADR sign-off.
- **Re-plan triggers during execution:**
  1. Active `lake`/`cargo` build contention on the host (keep `pciv/lean4/` standalone `lean`-only; check `Get-Process cargo,rustc` idle before offline Rust tests).
  2. Any semantic difference uncovered in `anomalon@98fca6ef`'s `+17` unique tests (`test_adversarial_m2*.py`, `test_adversarial_m3*.py`, `test_ffi*.py`) that affects the Python/Rust contract.
  3. Exact rational PageRank solver complexity (`rank.rs` vs `use_cases/rank.py`) requiring a dedicated matrix-solve helper beyond iterative power convergence.

---

## 3. Claim Discipline Summary

1. **What this plan supports:** A staged 7-day execution roadmap mapping Levels `00`–`10` and `nf_01`–`nf_03` of `010_oepciv/` plus pinned PFP/Anomalon PCiv sources into verifiable Lean, Python, and Rust milestones under `experiments/pfp/pciv/`.
2. **What it does not support:** Completion of Day 1–7 deliverables, live execution of any PCiv code/proof, or claims that evolutionary/Pareto ranking confers proof or promotion authority.
3. **Narrowest defensible claim:** Defines the proposed Day-1 to Day-7 implementation sequence, falsifiers, and exit gates for `experiments/pfp/pciv/` `v0.0 -> v1.0RC` pending human approval.
4. **Next step needed:** Human approval of [`05_pciv_v0_migration_plan.md`](05_pciv_v0_migration_plan.md) checkpoints **P-01**–**P-05** and this 7-day schedule before creating `experiments/pfp/pciv/` files or launching the `/swarm`.
