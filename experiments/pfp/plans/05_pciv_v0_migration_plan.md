# PFP PCiv Migration Plan (`v0.0` Core Architecture & Reconciliation)

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Status:** `PROPOSED` (awaiting human review — no execution started).  
**Terms (`holds_on`):** Read-only source provenance pinned below; zero files created inside `experiments/pfp/pciv/` yet (`experiments/pfp/pciv/` remains an untouched placeholder until human approval); zero mutations to `dag/derivation_dag.json`, root `lean4/`, or root `code/rust/`.

---

## 1. Purpose and Migration Objective

This plan specifies the `v0.0` reconstruction of **Prompt Civilization (`experiments/pfp/pciv/`)** from `proposal_fidelity_protocol_pfp`, `anomalon`, and [`education/9_omega_engine_documentation/010_oepciv/`](../../../education/9_omega_engine_documentation/010_oepciv/README.md).

Prompt Civilization manages content-addressed prompt genomes, witnessed inheritance DAGs, canalized mutation boundaries, Lamarckian retro-inheritance of antibody lessons, exact-rational multi-objective Pareto selection, inverse lineage PageRank, ecological reserves, forward causal taint, and durable append-only event logs—under the invariant that **a fitness or Pareto score is inspection telemetry only and never confers operational or promotion authority**.

`v0.0` extracts a clean, zero-float, tri-language kernel (**Lean `4.33.0` + Python `3.12` + standalone offline Rust**) without bulk-copying legacy repositories.

---

## 2. Pinned Read-Only Source Reconciliation

| Source Repository / Tree | Pinned SHA / Snapshot | Observed Scope & File Counts | Key Findings from Direct Inspection |
|---|---|---|---|
| `proposal_fidelity_protocol_pfp` (`pciv/`) | `7f3eb7d14e7a02b032844f34680acd3e8ba2655a` | `143` files (`documentation/` 47, `tests/` 31, `use_cases/` 23, `infrastructure/` 16, `domain/` 13, `frontend/` 6, `controllers/` 2, `profile/` 2, `scripts/` 2, `__init__.py` 1) + `pfp_core/{civilization.py,caller_feedback.py}` | Base clean-architecture PCiv package plus adversary-loop stress scripts (`run_evolutionary_stress_50gen.py`, `test_lamarckian_adversary_loop.py`, `test_run_u_cemetery_blocking_loop.py`, `test_barrier_ablation.py`). |
| `anomalon` (`omega_engine_prompt_civilization/`) | `98fca6ef5ee7468797c4f3f7a36b639bf0ab1303` | `157` files (`6` unique to `pfp:pciv/`; `20` unique to `anomalon:omega_engine_prompt_civilization/`) | Adds `controllers/workbench_controller.py`, `ffi.py`, Woland-adapted loop tests, and `17` witness/persistence/adversarial tests (`lineage_witness_fixtures.py`, `test_inheritance_edges_witnessed.py`, `test_journal_head_anchor.py`, `test_adversarial_m3_persistence_lineage.py`, `test_adversarial_m3_immunity_cochain.py`, `test_socratic_elenchus_stress.py`, `test_immune_store_catalog_path.py`, `test_adversarial_m2*.py`, `test_ffi*.py`). |
| `anomalon` Rust crates (`omega_prompt_civilization`, `omega_prompt_workbench`) | `98fca6ef5ee7468797c4f3f7a36b639bf0ab1303` | `omega_prompt_civilization` (`32` files: `antimorphism`, `civilization`, `convergence`, `crossover`, `domain`, `ecology`, `evidence`, `fitness`, `forge`, `genealogy`, `immune/*` [9 files], `immunity`, `lamarckian`, `learning_signals`, `matching`, `metabolism`, `pharmacy`, `prompt_family`, `prompt_family_v2`, `rank`, `rank_port`, `record`, `society`) + `omega_prompt_workbench` (`22` files) | `omega_prompt_civilization` includes 9 internal `src/immune/*` files that overlap `eis/`; `rank.rs` / `fitness.rs` / `forge.rs` / `genealogy.rs` / `ecology.rs` hold core Rust PCiv logic. |
| Local `010_oepciv` Docs & Lean Sketch | Checked-in `omega_codex` tree | [`00_current_source_map.md`](../../../education/9_omega_engine_documentation/010_oepciv/00_current_source_map.md), [`01_v10rc_system_design_and_integration.md`](../../../education/9_omega_engine_documentation/010_oepciv/01_v10rc_system_design_and_integration.md), [`levels/README.md`](../../../education/9_omega_engine_documentation/010_oepciv/levels/README.md) (`00`–`10`), [`nf_01`](../../../education/9_omega_engine_documentation/010_oepciv/normal_forms/nf_01_prompt_society_and_civilization.md)–[`nf_03`](../../../education/9_omega_engine_documentation/010_oepciv/normal_forms/nf_03_run_u_cemetery_and_antibody_gate.md), [`PromptCivilization.lean`](../../../education/9_omega_engine_documentation/010_oepciv/lean4/PromptCivilization.lean) (`97` lines) | Specifies Four-Tier Civilizational Topology, Two-Graph Separation, `d <= 10` `(1/2)^d` retro-inheritance, Pareto & PageRank exact `Q` contracts, Run-U cemetery, and flags `claim_status: verified` as a stale stamp. |

---

## 3. Seven Legacy PCiv Defects & Divergences Fixed from Day One

1. **Ecological Reserve Ratio Divergence:**
   - *Legacy divergence:* [`level_07_ecological_reserves_and_population.md`](../../../education/9_omega_engine_documentation/010_oepciv/levels/level_07_ecological_reserves_and_population.md) (`F-BIO-05`) specifies `3/5, 1/4, 3/20` (60% Front / 25% Unmeasured / 15% Baseline), whereas `pfp@7f3eb7d1:pfp_core/civilization.py` uses `60/30/10` (`Front` / `Unmeasured` / `Baseline`).
   - *`v0.0` fix:* Parameterize `PopulationPolicy` over exact rationals summing to `1` (`Front + Unmeasured + Baseline == 1`) with deterministic largest-remainder integer seat allocation and two explicit named presets (`LEVEL07_60_25_15` and `PFP_CORE_60_30_10`).
2. **Pareto Dimensionality & Zero-Pass Loophole:**
   - *Legacy divergence:* `ParetoFrontSelectorV1` ranks 2 axes (`correctness`, `cost`), while `pfp_core/civilization.py` ranks 4 axes (`pass_rate` up, `spent_microusd` / `total_tokens` / `wall_ms` down) and explicitly demotes zero-pass arms and candidates dominated by the direct baseline, counting failed and refused runs in the `pass_rate` denominator.
   - *`v0.0` fix:* Unify an exact-rational Pareto selector supporting configurable `(maximize, minimize)` objective tuples with mandatory non-zero measured passes (`passes >= 1`) and full failure+refusal denominator accounting.
3. **Unwitnessed Edges & Two-Graph Leakage:**
   - *Legacy risk:* Conflating precedent citations (`RetrievedPrecedent`) with causal lineage (`DirectMutation`, `Repair`, `Retry`) corrupts ancestral PageRank, retro-inheritance, and causal taint (`F-LINEAGE-01`).
   - *`v0.0` fix:* Require a `SealedCausalWitness` SHA-256 on every inheritance edge, enforce acyclicity (`CYCLE_DETECTED` refusal), and isolate the **Inheritance DAG** from the **Reference Graph** so reference edges never participate in retro-inheritance, PageRank, or taint propagation.
4. **Duplicated EIS Subsystems Inside `omega_prompt_civilization`:**
   - *Legacy overlap:* `omega_prompt_civilization/src/immune/*` (9 files) + `pharmacy.rs` duplicate EIS functionality.
   - *`v0.0` fix:* Keep `experiments/pfp/pciv/` cleanly separated from `experiments/pfp/eis/`: `pciv/` delegates antibody screening and Run-U cemetery checks strictly across a fail-closed `ImmuneScreenPort` interface without duplicating EIS logic.
5. **Minimal 97-Line `PromptCivilization.lean`:**
   - *Legacy state:* `010_oepciv/lean4/PromptCivilization.lean` has only 2 trivial theorems (`paretoDominates_irreflexive`, `lamarckianUpdate_preserves_id`) and leaves `isCausalStep` and `verifyClaimReceipt` unproved.
   - *`v0.0` fix:* Replace with substantive core-only Lean `4.33.0` (`import Init` only) theorems in `PfpPciv.lean`: strict partial order (`irreflexive`, `asymmetric`, `transitive`) of exact rational Pareto dominance, Two-Graph Separation invariance, canalized protected-span preservation, hop-bounded retro-inheritance attenuation (`d <= 10`, exact `(1/2)^d`, no relay horizon reset), order-independent forward causal taint fixpoint, exact largest-remainder allocation sum conservation, and `PROPOSED`-only non-authority (`AuthorityEffect.none`).
6. **Relay-Reset & Mass-Rejuvenation Bugs:**
   - *Legacy risks:* Re-relaying retro-inherited lessons could reset hop distance (`F-IMMUNE-09..10`), and touching one precedent entry could refresh the entire cache (`F-BIO-04`).
   - *`v0.0` fix:* Compute retro-inheritance hop distance directly on shortest Inheritance DAG edge path (`<= 10`) and track exact integer epoch half-life per individual precedent entry.
7. **Zero Floats & `terms` Discipline:**
   - Every rational score (`pass_rate`, Pareto objectives, `(1/2)^d` attenuation, PageRank weights, reserve shares, evaporation weights) uses `fractions.Fraction` in Python, `Ratio { num: i64, den: u64 }` in Rust, and cleared `Nat`/`Int` pairs in Lean. All prose and schemas use **`terms`** and `AuthorityEffect: None`.

---

## 4. Target `v0.0` Directory & Tri-Language Scope (`experiments/pfp/pciv/`)

When approved and executed, the `pciv/` migration creates the exact requested tree:

```text
experiments/pfp/pciv/
├── README.md                    # Scope, offline replay commands, non-landing boundary
├── paper.md                     # v0.0 PCiv architectural & formalization paper
├── paper_claim_ledger.md        # PCIV-01..PCIV-NN claim-to-evidence ledger
├── docs/
│   ├── 00_source_map_and_reconciliation.md
│   ├── 01_architecture_v0.md
│   └── 02_roadmap_v0_to_v1rc.md
├── lean4/
│   ├── README.md
│   └── PfpPciv.lean             # Standalone core-only Lean 4.33.0 (import Init only)
└── code/
    ├── pfp_pciv/                # Pure stdlib zero-float Python 3.12 package
    ├── tests/                   # Unit, adversarial, AST zero-float & parity_vectors.json
    └── rust/                    # Standalone [workspace] zero-dep Rust crate
```

### Tri-Language `v0.0` Module Map
- **Lean `4.33.0` (`lean4/PfpPciv.lean`, `import Init` only, zero `sorry`/custom axioms):**
  - `PromptGenome`, `ExecutionOccurrence`, `CanalizedSpan` (protected bytes unchanged under mutation).
  - `InheritanceEdge` vs `ReferenceEdge` (Two-Graph Separation theorem).
  - `RetroPacket` (`hop <= 10`, exact `(1/2)^hop`, no relay reset).
  - `ParetoObjective` & strict partial order theorems (`pareto_irreflexive`, `pareto_asymmetric`, `pareto_transitive`) + zero-pass exclusion theorem.
  - `TaintState` monotone fixpoint & order-independence on finite edge sets.
  - `LargestRemainderAllocation` sum preservation (`front + unmeasured + baseline == total`).
  - `CandidateEnvelope` (`status == proposed` only; `AuthorityEffect.none` preserved across selection, ranking, and event logs).
- **Python (`code/pfp_pciv/`) & Standalone Rust (`code/rust/`):**
  - `genome.py` / `genome.rs`: content-addressed `PromptGenome` (governed material vs `ExecutionOccurrence`) + protected `CanalizedSpan` validator (`CANALIZED_SPAN_VIOLATION`).
  - `lineage.py` / `lineage.rs`: Two-Graph Separation (`InheritanceDAG` gated by `SealedCausalWitness`, `CYCLE_DETECTED`, vs `ReferenceGraph`).
  - `lamarckian.py` / `lamarckian.rs`: hop-bounded retro-inheritance (`d <= 10`, exact `Fraction(1, 2**d)` / `Ratio`) + Run-U cemetery interment & pre-execution check via fail-closed EIS port.
  - `fitness.py` / `fitness.rs`: exact rational 2-axis & 4-axis Pareto front selector (zero-pass demotion, baseline comparison, failed+refused denominator).
  - `pagerank.py` / `pagerank.rs`: exact rational Inverse Lineage PageRank fixed-point certificate (`core.spectral.pagerank.v2` parity, inspection-budget only).
  - `reserves.py` / `reserves.rs`: ecological reserve allocator (largest remainder, disjoint `Front`/`Unmeasured`/`Baseline` buckets) + per-entry epoch half-life precedent evaporation.
  - `taint.py` / `taint.rs`: least-fixed-point forward causal taint (order-independent) vs global rule custody invalidation.
  - `event_log.py` / `event_log.rs`: durable append-only JSONL + CAS store with producer-minted deterministic UUIDv5/IDs, `payload_sha256`, head-anchor check, and crash-replay idempotence.
  - `parity_vectors.json`: shared cross-language vectors covering genome hashing, protected-span refusal, cycle/unwitnessed-edge refusal, Two-Graph separation, `d=0..11` retro-inheritance attenuation, 4-axis Pareto fronts, PageRank certificates, reserve allocation, taint fixpoint order independence, and event-log head-anchor checks.

### Seam Contracts with Sibling Pillars
- **To [`operads/`](../operads/README.md):** `pciv/` emits candidate skills/anti-ops strictly as `PROPOSED` envelopes into `operads/` inventory validation; self-promotion returns `AUTHORITY_VIOLATION`.
- **With [`eis/`](../eis/README.md):** `pciv/` calls EIS for Thymus, Two-Signal, and Run-U antibody screening through a fail-closed port (`ImmuneScreenPort`), never duplicating EIS modules internally.
- **With [`workflows/`](../workflows/README.md):** `workflows/` consumes `pciv/` event-log head anchors and execution occurrences for bounded outer-loop runs (`wf09`, `wf29`, `wf55`).

---

## 5. Proposed `/swarm` Execution Roster (Not Launched — Awaiting Review)

When approved, execution uses the same 8-seat non-overlapping swarm pattern verified on `operads/`:
1. `scaffolder`: creates `experiments/pfp/pciv/` subdirectories + `docs/00..02` only.
2. `source-auditor` (read-only): audits `pfp@7f3eb7d:pciv/`, `anomalon@98fca6e:omega_engine_prompt_civilization/` + `omega_prompt_civilization` + `010_oepciv/` and posts exact reconciled schemas, PageRank parameters, and fitness contracts.
3. `lean-author`: owns `experiments/pfp/pciv/lean4/` only (standalone `lean` `4.33.0`, never `lake build`).
4. `python-author`: owns `experiments/pfp/pciv/code/pfp_pciv/` and `experiments/pfp/pciv/code/tests/` (including `parity_vectors.json`).
5. `rust-author`: owns `experiments/pfp/pciv/code/rust/` only (`cargo test --offline` + `clippy`, matching `parity_vectors.json`).
6. `paper-author`: owns `experiments/pfp/pciv/{README.md, paper.md, paper_claim_ledger.md}` only, synced strictly to verified tool outputs.
7. `verifier` (read-only): runs all 6 independent gates (layout/scope, standalone `lean` + `#print axioms`, Python tests + zero-float AST scan, Rust offline tests + `clippy` + zero-`f32`/`f64`, parity vectors, and claim hygiene/links).
8. `monitor`: stall monitor.

---

## 6. Human Review Checkpoints (`P-01`–`P-05`)

| Decision ID | Question Requiring Human Choice | Options | Default Recommendation |
|---|---|---|---|
| **P-01** | Default ecological reserve allocation preset | **(A)** Support both named presets (`LEVEL07_60_25_15` = `3/5, 1/4, 3/20` and `PFP_CORE_60_30_10` = `3/5, 3/10, 1/10`), defaulting to `LEVEL07_60_25_15`; **(B)** Default to `PFP_CORE_60_30_10`. | **(A)** Preserves exact compatibility with both `010_oepciv` Level 07 and `pfp_core/civilization.py`. |
| **P-02** | Exact rational Inverse Lineage PageRank in `v0.0` vs Day 4 | **(A)** Include exact rational iterative PageRank + fixed-point residual certificate in `v0.0` Day 1; **(B)** Defer PageRank solver to Day 4 (`v1.0RC`). | **(B)** Keep `v0.0` focused on core genome, two-graph lineage, retro-inheritance, Pareto, taint, and event log; add PageRank on Day 4. |
| **P-03** | Seed replay fixtures for `pciv/` | **(A)** Synthetic self-contained fixtures in `v0.0` + optional read-only loader for [`experiments/pfp_data/`](../pfp_data/owe_200.md) (`28` records) on Day 2; **(B)** Ingest `pfp_data/` directly in `v0.0`. | **(A)** Keeps `v0.0` tests fast and deterministic, then exercises real `pfp_data/` lineage (`prompt_1` -> `prompt_1a`/`retry_1` -> `seed_01`) on Day 2. |
| **P-04** | Sequencing relative to `operads/` and `eis/` | **(A)** Build `operads/` Day-2..7 and `eis/` `v0.0` first, then `pciv/` `v0.0` (so `pciv/` tests wire into real `operads/` & `eis/` ports); **(B)** Build `pciv/` `v0.0` standalone next with mocked port interfaces. | **(A)** Aligns with dependency order (`operads` -> `eis` -> `pciv`). |
| **P-05** | Language targets for `pciv/` `v0.0` | **(A)** Lean `4.33.0` + Python `3.12` + standalone Rust (`1.99.0`); **(B)** Also add C# or TypeScript in `v0.0`. | **(A)** Matches `operads/` `v0.0` and keeps cross-language parity tight across the 7-day timeline. |

---

## 7. Claim Discipline Summary

1. **What this plan supports:** Complete source reconciliation (`pfp@7f3eb7d1:pciv/`, `anomalon@98fca6ef:omega_engine_prompt_civilization/`, Rust `omega_prompt_civilization`/`omega_prompt_workbench`, and `010_oepciv/`), seven concrete legacy defects to fix, target `v0.0` architecture, swarm roster, and 5 human decision checkpoints.
2. **What it does not support:** Creation of any file inside `experiments/pfp/pciv/`, execution of any `pciv/` tests or Lean proofs, or approval to launch the swarm.
3. **Narrowest defensible claim:** Documents the unexecuted `v0.0` migration architecture and open human choices for `experiments/pfp/pciv/`.
4. **Next step needed:** Human review of Checkpoints **P-01**–**P-05** and [`06_pciv_v0_to_v1rc_7day_plan.md`](06_pciv_v0_to_v1rc_7day_plan.md) before creating files or launching the `/swarm`.
