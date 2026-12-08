# Phase 2 Research Design: Seven-Topic Decomposition of `experiments/pfp/` & `experiments/woland/` and World B/C Rust Reconciliation

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Observed Commits:** `omega_codex_1@0f84e12180`, `anomalon@5b766e181b8d00f8dcfd88a8e36a2a45ca412497` (`#1790`), `code/rust/anomalon/inventory.tsv` SHA-256 baseline.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):** This Phase 2 research plan has force only on its declared inspection **terms** (`holds_on`: direct read-only inspection of `experiments/pfp/` [all `18` directories and `experiments/pfp/docs/01_REVIEW_NOTES_PFP_AND_WORKFLOWS.md` through `experiments/pfp/docs/08_WOLAND_INTEGRATION_ARCHITECTURE.md`], `experiments/woland/` [`38` files], `education/anomalon/` [`000_oepfp`–`009_oeops`], `code/rust/` [`92` workspace packages], and `C:\Users\a343o\source\repos\anomalon` at `5b766e181b8d00f8dcfd88a8e36a2a45ca412497` [`origin/main` `#1790`, `2026-12-08T00:43:21Z`, superseding Stage-1 baseline commit `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e`]; `supplies_terms`: actionable per-topic team charters, a de-waterfalled Wave 0 `wave0_spine_lock.json` gate, disjoint file-level ownership across `experiments/pfp/`, falsifiable research questions `RQ-*`, Tier 1/Tier 2 empirical gating, and executable negative-control regressions). Phase 1 performs **zero** file moves or decompositions out of `experiments/pfp/` or `experiments/woland/`.

---

## 1. Phase 2 Mandate & Staged Hybrid Execution Strategy

Following `experiments/woland/design/05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md` §3 and `SPEC.md` §3.4, Phase 2 teams must **not** decompose `experiments/pfp/` (`35,409` files) and `experiments/woland/` (`38` files) either as one monolithic sweep or as uncoordinated silos. Instead, Phase 2 executes a **3-Wave Staged Hybrid Protocol** (mirroring the codebase's $C^0 \to C^1$ Čech gluing discipline):

- **Wave 0 — Minimal Shared Spine Lock (`wave0_spine_lock.json`, De-Waterfalled — `OPP-01`, `OPP-05`, `OPP-08`):** Rather than blocking Wave 1 on all `30+` topic-local decisions, Wave 0 requires sign-off ONLY on **3 cross-cutting blockers** serialized into a machine-checkable `wave0_spine_lock.json`: (1) `D-wo_005-1` live-workspace ownership (`code/rust/protocol/` + `symbol_host_runtime` authoritative vs `experiments/pfp/code/rust/`), (2) `W-02` `4 -> 2` canonical JSON cut (`omega-canonical-v1` + `rfc8785-jcs`), and (3) `W-03` immediate in-place repair of verified live defects (`OBS-05` `operand.rs`, `OBS-09`/`CHAL-09` `prompt_artifact.rs` + `driver.rs`, `#1778` `lean_verify.rs`, and `live_openrouter_transport.py:9` import fix). Topic-local decisions (`OP-DEC-*`, `EIS-DEC-*`, `PCIV-DEC-*`, `COG-DEC-*`, `W-04`/`W-05`, `DX1`, `WOL-DEC-01`) move into their respective Wave 1 / Wave 2 team gates, backed by a commit-pin drift check (`omega_codex_1@0f84e12180`, `anomalon@5b766e18`, `code/rust/anomalon/inventory.tsv`).
- **Wave 1 — Seven Parallel Topic Decomposition Teams (With Disjoint Ownership Matrix — `OPP-06`):** Seven specialized teams decompose `experiments/pfp/` and `experiments/woland/` assets under the strict non-overlapping file ownership matrix in §2.1 while keeping `experiments/pfp/plans/` (`17` files) and `experiments/pfp/pfp_data/` (`35` files) under their `CHAL-04` `7/9/19` and `4/11/2` partitions.
- **Wave 2 — Cross-Pillar Seam Gluing & World B/C Rust Reconciliation ($C^1$ Audit):** Execute Tier 1 vs Tier 2 empirical-signal gating (§2.2), resolve remaining `OBS-*` seams, reconcile `code/rust/anomalon/` crates against `code/rust/Cargo.toml` under `D-wo_005-1`, and run executable negative-control regressions before any PR or promotion packet.

---

## 2. Mandatory Negative & Null Controls (Binding on All Seven Teams)

Every Phase 2 team **MUST** preserve the following six negative/null controls verbatim in regression suites, claims tables, and exit reports:

1. **`WF52` (`experiments/pfp/workflows/wf52_finite_qm_benchmark/README.md`):** `0/24` error-free mathematical answers across frozen live attempts (`88/100` peak) + `NATIVE_BINARY_CHANGED` custody failure (`experiments/pfp/workflows/wf52_finite_qm_benchmark/native_sidecar_host/build_receipt.json` citing `dag\benchmark\...` `[HISTORICAL_PATH_MOVED]`).
2. **`WF53` (`experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md`):** Zero offline delivery delta (`pfp_eis_pciv_regulated == direct_with_public_checks` on `t1`–`t4`; `decide()` holds only on host danger).
3. **`GUEST_SHOWCASE_V1RC.md` (`experiments/pfp/plans/GUEST_SHOWCASE_V1RC.md`):** Zero holdout delta in the 6-arm sealed curriculum replay (`full loop == PFP alone`), plus absent `.github/workflows/deploy_showcase_v1rc.yml` `[ABSENT_ON_DISK]` and `experiments/pfp/lean4/PfpKernel.lean` `[ABSENT_ON_DISK]`.
4. **`R2`–`R4` (`C:\Users\a343o\source\repos\anomalon\omega_engine_woland\documentation\absorbed_swarm_experiments.md`):** `-0.001` in-prompt LGGR guidance delta vs `+0.268` deterministic host enforcement delta.
5. **`14.30x` (`COPP-v2-COMPACT`):** Non-semantic lexical compression ratio (`18,162 -> 1,270` tokens in historical `pilot_008`) where an empty output seed arm recorded `passed=true`.
6. **`omega_sandbox` `IsolationUnavailable` (`code/rust/protocol/sandbox/`):** Both `code/rust/protocol/sandbox/posix.rs` and `code/rust/protocol/sandbox/windows.rs` fail closed in `omega_codex_1` rather than treating Windows Job Objects alone as isolation.

### 2.1 Disjoint File-Level Ownership Matrix Across `experiments/pfp/` (`OPP-06`)

To prevent duplicate or conflicting Wave 1 moves, every directory and `pfp_core/` module in `experiments/pfp/` has **at most one primary owner**:

| `experiments/pfp/` Subtree / File | Primary Wave 1 Owner | Explicit Cross-Team Read-Only Dependencies |
|---|---|---|
| `ops/adversary/`, `code/rust/core_adversary/` | **Topic 1 (`woland`)** | Read-only contract consumer: `cog_ops` (`WolandBoutRequestV1`), `eis` (`ImmuneAntibodyPort`), `operating_system` (FFI wrapper). |
| `pfp/` (excl. `pfp/ffi.py` & `pfp/domain/immune/`), `pfp_lab/`, `contracts/`, `workflows/` (all 57 + `dag/`/`library/`/`tasks/`), `experiments/`, `lean4/`, `governance/`, `dag/`, `atlas/`, `plans/`, `pfp/pfp_data/` (excl. 5 YAML seeds), `tests/`, `docs/` | **Topic 2 (`pfp`)** | Shared core `pfp_core/` partitioned explicitly by module below; `pfp/ffi.py` routed to `operating_system`, `pfp/domain/immune/` routed to `eis`. |
| `pfp_core/{fidelity,funnel_v1rc,legacy_importer,llm_mechanisms,normalize,outer_loop_v1rc,release_surface_v1rc,sequential_ablation_v1rc}.py` | **Topic 2 (`pfp`)** | Consumed read-only by `woland` and `operads` tests. |
| `operads/`, `pfp_core/workflow_families/`, `pfp_core/operad_ledger.py`, `pfp_core/operad_pipe.py`, `code/rust/pfp_operads/`, `code/rust/core_operads/`, `code/rust/core_operad_canon/` | **Topic 3 (`operads`)** | Calls `ImmuneScreenPort` defined by Topic 5 (`eis`), zero direct `omega_epistemic_immune_system` Cargo dep. |
| `pciv/`, `pfp_core/civilization.py`, `pfp_data/` (`5` `.yaml` seeds + `2` verified `.md` + `2` failure `.md` + `7` lineage roots), `code/rust/core_prompt_civilization/` | **Topic 4 (`pciv`)** | Consumes `admitted` antibody status from Topic 5 (`eis`). |
| `eis/`, `pfp/domain/immune/`, `pfp_core/{immunity,immune_host,caller_feedback,exclusions,wave4_parity_harness}.py`, `code/rust/core_epistemic_immune_system/` | **Topic 5 (`eis`)** | Exports `ImmuneScreenPort` to `operads`, `pciv`, and `woland`. |
| `ops/operating_system/`, `ops/operations/`, `pfp/ffi.py`, remaining `pfp/ops/` runtime (`engine/`) | **Topic 7 (`operating_system`)** | Owns single OEOS FFI seam (`RustSymbolGameHost` + `Result[..., Refusal]`) for Topics 1–5. |
| `[NONE_DIRECT]` in `experiments/pfp/` (World C `omega_engine_cognitive_operations/` + `experiments/woland/02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md` `PFP-IG-05..10`) | **Topic 6 (`cog_ops`)** | Tier 2 thin probe adapter calling `WolandBoutRequestV1` owned jointly with Topic 1 (`woland`). |

### 2.2 Empirical-Signal Priority Tiering Gate (`OPP-10`)

Because verified negative controls (`WF52` `0/24`, `WF53` zero offline delta, `GUEST_SHOWCASE_V1RC.md` zero holdout delta, `R2`–`R4` `-0.001` vs `+0.268`) show zero delivery gain from offline evolutionary/persona wrappers alone:
- **Tier 1 (Execute & Verify First — Deterministic Host Infrastructure):** World B `OBS-05`/`09`/`CHAL-09`/`#1778` repairs, World C `live_openrouter_transport.py:9` import fix, `BudgetLedger` `PRE_DISPATCH_REFUSED` vs `POST_DISPATCH_UNKNOWN` separation, `persistent daemon.rs` FFI benchmark (replacing up to `12 MiB` tempfile CLI overhead per act where feasible), `TwoSignalDangerGate` + `TWO_SIGNAL_COLLAPSE` enforcement (`OBS-07`/`11`), and fail-closed `omega_sandbox` posture.
- **Tier 2 (Research-Gated / Quarantined Until Tier 1 Passes):** Full `cog_ops` port (keep scoped as thin probe provider pending `COG-DEC-01`), `omega_prompt_workbench` simplicial complex integration, `LamarckianLoopService` AST curvature (`UNMEASURED_CURVATURE` remains fail-closed unless paired with exact solver receipts), and multi-epoch PCIV/persona evolution. Tier 2 components cannot graduate into default workflows without matching or exceeding `direct_with_public_checks` on an audited matched-spend benchmark.

---

## 3. Per-Topic Team Charters, Research Questions (`RQ-*`), Decomposition Targets & Checkpoints

### Topic 1: `woland` — Retinue Swarm, `woland.exe` Consolidation & Diagnostic Contract Boundary

- **Team Charter:** Consolidate Woland swarm design docs, 7-act `AdversarySwarm` / `OmegaEngineWolandSwarm` orchestration, Teamwork v1–v4, research loop governance (`WF_RESEARCH_PFP` + OEARS), and `woland.exe` target Rust specs into `experiments/anomalon/woland/`, while keeping `code/rust/core/contracts/enforcement_governance_woland.rs` fail-closed and diagnostic-only.
- **Falsifiable Research Questions:**
  - `RQ-WOL-01`: Can `experiments/pfp/ops/adversary/` (`AdversarySwarm` / `AdversarySpineV1`) and `C:\Users\a343o\source\repos\anomalon\omega_engine_woland\` converge onto one parametric `SwarmSpecializationV1` + `omega_woland::stage::DeterministicScheduler` interface without widening the `11` `PortName`s or `7` `RoutingTerminal`s? (*Falsifier:* `SwarmSpecialization::validate_within` rejects any child widening; `AdversarySpineV1` parity tests pass against `code/rust/runtime/symbol_host_runtime/`.)
  - `RQ-WOL-02`: Does replacing `json.dumps(..., default=str)` in `experiments/pfp/ops/adversary/use_cases/base_swarm/adversary_swarm.py` lines `113`–`116` (`OBS-02`) with `omega-canonical-v1` / `rfc8785-jcs` break any golden fixture replay? (*Falsifier:* Hostile float `0.1` input returns typed refusal instead of coercing.)
  - `RQ-WOL-03`: Can the `36` byte-identical gate YAMLs (`omega_engine_woland/the_master_and_margarita/gates/` vs `omega_engine_pfp/infrastructure/yaml/gates/` `[EXTERNAL_ANOMALON]`) and `PFP-07-THE-MASTER` vs `PFP-07-MASTER` drift be isolated into `omega_retinue_specs` without triggering `omega_contracts/build.rs` workspace rebuilds, and should PFP consume them by Cargo dep or generated snapshot (`WOL-DEC-01`)?
  - `RQ-WOL-04` *(Added via `OPP-04`)*: Can `WF_RESEARCH_PFP` (`7-act`), `OEARS` (`8-stage`), and `Teamwork` (`11/12-stage`) run under one parametric `DeterministicScheduler` (`max_parallelism == 1`) without violating any stack's flow hysteresis `[0.8, 1.2]` or KL `[0.15, 3.5]` intergate invariants (`Pillar 1` falsifier)?
- **Concrete Decomposition Targets:**
  - From `experiments/pfp/`: `experiments/pfp/ops/adversary/` (`144` files), `experiments/pfp/code/rust/core_adversary/` (`96`+ files, archival reference), `experiments/pfp/docs/02_REVIEW_NOTES_WOLAND_AND_RUST_RUNTIME.md`, `experiments/pfp/docs/08_WOLAND_INTEGRATION_ARCHITECTURE.md`, `experiments/pfp/plans/rust_ownership_ruling_2026-11-16.md` -> `experiments/anomalon/woland/`.
  - From `experiments/woland/`: `experiments/woland/00_INDEX.md`, `01_WOLAND_PYTHON_CORE_AND_SWARM.md`, `02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md`, `03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md`, `04_WOLAND_TESTS_AND_EVIDENCE_LEDGER.md`, `05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md`, `90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`, `FILE_COVERAGE_LEDGER.md`, `design/00_DESIGN_INDEX.md`, `design/04_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md`, `design/05_AUTOPOIETIC_SWARM_ARCHITECTURE_AND_PROMPTS.md`, `design/P0_SHARED_SPINE_LOCK.md`, `design/P4_DDC_COHOMOLOGY_AND_WOLAND_TASKS.md`, `design/P5_CROSS_PILLAR_SEAM_GLUING.md`, and `_archive/` (`15` files, `372,512` B read-only provenance) -> `experiments/anomalon/woland/` (with `_archive/` preserved read-only).
  - World B / World C Rust Reconciliation: `code/rust/core/contracts/enforcement_governance_woland.rs` + `code/rust/checks/checks_g08/` + `code/rust/checks/checks_g09/` vs `code/rust/anomalon/crates_rs/omega_woland/` + `omega_woland_bench/` (with `education/anomalon/005_oewoland/`).
- **Open Decision Checkpoints:** `W-01` (`D-wo_005-1` Rust ownership & `CHAL-11`), `W-02` (`OBS-01`/`02` 4->2 JSON cut), `W-03` (`OBS-05`/`07`/`09`/`10`/`11` in-place repair), `W-04` (`#1778` `lean_verify.rs`), `W-05` (`omega_sandbox` `IsolationUnavailable`), `WOL-DEC-01` (`omega_retinue_specs` single-home vs versioned snapshot release cadence), `WOL-DEC-02` (`enforcement_governance_woland.rs` Python->Rust runtime binding vs Rust-only check status).

---

### Topic 2: `pfp` — Proposal Fidelity Protocol, Turn Wire, Workflows (`wf01`–`wf57`) & Symbol Host

- **Team Charter:** Decompose `experiments/pfp/` protocol core, `wf01`–`wf57` (`wf0001`–`wf0005`, `48` `workflow_families`, `pfp_lab/`, `pfp_data/` `7/9/19`, `plans/` `4/11/2`, `lean4/`, `atlas/`) into `experiments/anomalon/pfp/`, fix the 7 `WF1`–`WF5` defects and `live_openrouter_transport.py` import drift, and reconcile `code/rust/runtime/symbol_host_runtime/` with `code/rust/anomalon/crates_rs/omega_symbol_game_runtime/` and `omega_symbol_game/`.
- **Falsifiable Research Questions:**
  - `RQ-PFP-01`: Does fixing the `code/rust/runtime/symbol_host_runtime/driver.rs` lines `217`, `224`, `251` (`"RED"`/`"BLUE"`/`"RED_BLUE"`) vs `code/rust/runtime/symbol_host_runtime/prompt_artifact.rs` lines `247`–`253`, `276`–`283` (`"Open"`/`"Closed"`/`"Exact"`) mismatch (`CHAL-09`) and removing `.parse::<f64>()`/`as f64` (`OBS-09`) allow every `driver::next_prompt` output to pass `prompt_artifact::validate`? (*Falsifier:* Round-trip test in `code/rust/runtime/symbol_host_runtime/` fails if any `"RED"`/`"BLUE"` or `f64` passes validation.)
  - `RQ-PFP-02`: Can `lean_verify.rs` in World B adopt `#1778` `MANDATORY_FORBIDDEN_CONSTRUCTS` (`run_elab`, `run_meta`, `run_tac`) from `code/rust/anomalon/crates_rs/omega_symbol_game_runtime/src/lean_verify.rs` without regressing `experiments/pfp/lean4/` (`v4.35.0`, `L2D`/`L3D`) or `funnel_survivor_replay.md`? (*Falsifier:* Hostile Lean fixture with `run_elab`/`run_meta`/`run_tac` fails `scan_lean_sources`.)
  - `RQ-PFP-03`: When the 7 `WF1`–`WF5` committee defects (`experiments/pfp/plans/2026_11_05_committee_report.md`) are repaired, does `WF52` or `WF53` still satisfy the negative-control baseline (`0` offline delta, `NATIVE_BINARY_CHANGED` resolved only via explicit re-pinning)?
- **Concrete Decomposition Targets:**
  - From `experiments/pfp/`: `experiments/pfp/pfp/`, `experiments/pfp/pfp_core/` (core `fidelity.py`, `funnel_v1rc.py`, `outer_loop_v1rc.py`, `release_surface_v1rc.py`, `sequential_ablation_v1rc.py`, `llm_mechanisms.py`), `experiments/pfp/pfp_lab/`, `experiments/pfp/contracts/`, `experiments/pfp/workflows/` (`wf01`–`wf57`, `dag/`, `library/`, `tasks/`, `experiments/`), `experiments/pfp/experiments/`, `experiments/pfp/lean4/`, `experiments/pfp/governance/`, `experiments/pfp/dag/`, `experiments/pfp/atlas/`, `experiments/pfp/plans/`, `experiments/pfp/pfp_data/`, `experiments/pfp/tests/`, `experiments/pfp/docs/01_REVIEW_NOTES_PFP_AND_WORKFLOWS.md`, `03_PFP_CANONICAL_ARCHITECTURE_AND_PLAN.md`, `04_CRITIQUE_AND_DISSENT_RECORD.md` -> `experiments/anomalon/pfp/`.
  - From `experiments/woland/`: `experiments/woland/07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md`, `08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md`, `design/01_MODERN_SYMBOL_GAME_PFP.md`, `design/P1_MODERN_SYMBOL_GAME_PFP.md` -> `experiments/anomalon/pfp/`.
  - World B / World C Rust Reconciliation: `code/rust/runtime/symbol_host_runtime/` (`81` files) + `experiments/pfp/code/rust/pfp/` + `experiments/pfp/code/rust/pfp_runtime/` vs `code/rust/anomalon/crates_rs/omega_symbol_game_runtime/` (`src/symbol_game_host.rs`, `src/lean_verify.rs`) + `omega_symbol_game/` + `omega_context_verify/` + `omega_replay/` (with `education/anomalon/000_oepfp/` and `001_oelggr/`).
- **Open Decision Checkpoints:** `D-01`..`D-05` (`00_master_pfp_migration_plan.md`), `D-wo_005-1` Rows 1–2 (`omega_symbol_game_runtime` / `pfp_runtime`, `omega_symbol_game` / `pfp`), `C-01`..`C-04`, `W-04`.

---

### Topic 3: `operads` — Coloured Operads, `SkillOperandV1`, Workflow Families & Obstruction Transfer

- **Team Charter:** Reconcile the dual-origin `experiments/pfp/operads/` tree (`v0.0` `C_10` Lean/Python/Rust kernel + deposited `proposal_fidelity_protocol_pfp` tree) and `48` `workflow_families` into `experiments/anomalon/operads/`, close `OBS-03`–`OBS-05`/`OBS-10`, and converge the 4 live Rust operad crates (`omega_operad_canon`, `engine_operad_theory`, `omega_operads`, `pfp_operads`) + `omega_obstruction_transfer`.
- **Falsifiable Research Questions:**
  - `RQ-OP-01`: Does replacing silent `continue;` in `code/rust/runtime/symbol_host_runtime/operand.rs` lines `122`–`135` (`OBS-05`) with `select_operands_for_injection_checked` preserve all `<= 3` operand / `<= 1200` token injection invariants while rejecting every `Candidate`/`Suppressed` input with `UnpromotedOperandRefused`?
  - `RQ-OP-02`: Can `WF19`, `WF41`, and `WF51` (`experiments/pfp/pfp_core/workflow_families/layer7.py`) be ported into `code/rust/protocol/pfp_operads/families/` (`45` `HostedFamily` + `3` CLI = `48/48`) while retiring the 348-line duplicate `code/rust/protocol/pfp_operads/families/immune.rs` onto `pfp_immune` / `ImmuneScreenPort` without adding `omega_epistemic_immune_system` as a `pfp_operads` Cargo dependency?
  - `RQ-OP-03`: Does closing `engine_operad_theory::foundation::OperadColour::new` behind `admit_colour` / $\mathcal{C}_{10}$ (`UNDECLARED_COLOUR`) and removing `f64` from `code/rust/protocol/operads/skill_garden.rs` (`OBS-10`) preserve `experiments/pfp/operads/code/tests/parity_vectors.json` parity?
- **Concrete Decomposition Targets:**
  - From `experiments/pfp/`: `experiments/pfp/operads/` (`2,190` files, separating `v0.0` `experiments/pfp/operads/lean4/PfpOperads.lean` + `experiments/pfp/operads/code/` from deposited `experiments/pfp/operads/skills/`, `experiments/pfp/operads/patterns/`, `experiments/pfp/operads/receipts/`, `experiments/pfp/operads/catalog/`, `experiments/pfp/operads/registry/`), `experiments/pfp/pfp_core/workflow_families/`, `experiments/pfp/pfp_core/operad_ledger.py`, `experiments/pfp/pfp_core/operad_pipe.py`, `experiments/pfp/plans/01_operads_v0_to_v1rc_7day_plan.md`, `experiments/pfp/plans/funnel_survivor_replay.md`, `experiments/pfp/docs/05_EXPANSION_PLAN_OPERADS.md` -> `experiments/anomalon/operads/`.
  - From `experiments/woland/`: `experiments/woland/06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md` (operad sections), `experiments/woland/design/02_EXACT_OPERADS_AND_REUSE.md`, `experiments/woland/design/P2_EXACT_OPERADS_AND_REUSE.md` -> `experiments/anomalon/operads/`.
  - World B / World C Rust Reconciliation: `code/rust/protocol/operad_canon/`, `code/rust/protocol/operads/`, `code/rust/protocol/pfp_operads/` (`42` `wf*`), `code/rust/protocol/obstruction_transfer/`, `code/rust/math/operad_theory/` vs `experiments/pfp/code/rust/pfp_operads/` (`36` `wf*`) + `core_operads/` + `core_operad_canon/` and `code/rust/anomalon/crates_rs/omega_operad_canon/tests/` + `pfp_operads/tests/` (with `education/anomalon/002_oeop/`).
- **Open Decision Checkpoints:** `OP-DEC-01`..`OP-DEC-06`, `D-wo_005-1` Rows 6–8 (`CHAL-11`).

---

### Topic 4: `pciv` — Prompt Civilization, Two-Graph Lineage, Lamarckian Loop & Ecological Reserves

- **Team Charter:** Replace the misleading 7-line `experiments/pfp/pciv/README.md` stub, decompose the 143 deposited PCIV files + `experiments/pfp/pfp_data/` (`5` `.yaml` seeds + `2` host-verified `.md` witnesses + `7` lineage roots) into `experiments/anomalon/pciv/`, and reconcile `code/rust/protocol/prompt_civilization/` (`ExactPageRankSolverV1` `17/20`, `60/30/10` vs `60/25/15`) with `code/rust/anomalon/crates_rs/omega_prompt_workbench/`.
- **Falsifiable Research Questions:**
  - `RQ-PCIV-01`: Under `ExactPageRankSolverV1::solve_evidence` + `verify_certificate` over `seed_01` -> `seed_02` -> `seed_03` and `owe_200` -> `owe200_seed_01` -> `owe200_seed_02`, do `RetrievedPrecedent` edges produce **zero** change in PageRank weights, `(1/2)^d` Lamarckian attenuation (`1 <= d <= 10`), and forward causal taint?
  - `RQ-PCIV-02`: Does parameterizing `PopulationPolicyV1` (`Core603010` vs `Level07_602515`) satisfy `exp + mat + unm == n` for all `n >= 0` in both Rust and Python without breaking `pfp_immune::handle_select`?
  - `RQ-PCIV-03`: Does `LamarckianLoopService::extract_cochain_from_ast` (`experiments/pfp/pciv/use_cases/lamarckian_loop.py`) fail closed with `UNMEASURED_CURVATURE` unless paired with an exact solver receipt, preventing `CounterfeitExactness`?
- **Concrete Decomposition Targets:**
  - From `experiments/pfp/`: `experiments/pfp/pciv/` (`144` files), `experiments/pfp/pfp_core/civilization.py`, `experiments/pfp/pfp_data/` (`5` `.yaml` seeds + `2` verified `.md` + `2` compiler-failure `.md` + `7` prompt roots; quarantine `19` `REJECTED`), `experiments/pfp/plans/05_pciv_v0_migration_plan.md`, `06_pciv_v0_to_v1rc_7day_plan.md`, `experiments/pfp/docs/07_EXPANSION_PLAN_PCIV.md` -> `experiments/anomalon/pciv/`.
  - From `experiments/woland/`: `experiments/woland/06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md` (PCIV sections), `experiments/woland/design/03_PCIV_AND_EIS_LIFECYCLE.md`, `experiments/woland/design/P3_PCIV_AND_EIS_LIFECYCLE.md` -> `experiments/anomalon/pciv/`.
  - World B / World C Rust Reconciliation: `code/rust/protocol/prompt_civilization/` (`45` `.rs` files) + `experiments/pfp/code/rust/core_prompt_civilization/` vs `code/rust/anomalon/crates_rs/omega_prompt_workbench/` (`22` files) + `omega_engines/src/quantum/prompt_density.rs` (with `education/anomalon/004_oepciv/`).
- **Open Decision Checkpoints:** `PCIV-DEC-01`..`PCIV-DEC-05`, `D-wo_005-1` Row 5 (`Repaired` control).

---

### Topic 5: `eis` — Epistemic Immune System, 4-Engine Convergence & Two-Signal Independence

- **Team Charter:** Decompose the dual-origin `experiments/pfp/eis/` tree (`ATL-P006-009` finite slice + `272` deposited files) and `experiments/pfp/pfp_core/` immune bridges into `experiments/anomalon/eis/`, collapse the 4 coexisting immune engines onto `omega_epistemic_immune_system` + `pfp_immune`, and close `OBS-07`/`OBS-11` (`CHAL-12`).
- **Falsifiable Research Questions:**
  - `RQ-EIS-01`: When `code/rust/protocol/epistemic_immune_system/pfp_turn_loop.rs` Signal-2-alone `DEFENSIVE_LOCKDOWN` is quarantined and `pfp_immune::handle_decide` (`!match_present && danger_present`) is coordinated across `code/rust/protocol/pfp_immune/main.rs`, `experiments/pfp/pfp_core/immunity.py`, `code/rust/protocol/pfp_operads/families/immune.rs`, and `experiments/pfp/tests/integration/test_eis_wave4_parity_harness.py` (`CHAL-12`), does every `TWO_SIGNAL_COLLAPSE` adversarial permutation pass fail-closed?
  - `RQ-EIS-02`: Does replacing `code/rust/protocol/prompt_civilization/immune/` (`9` files) with direct `omega_epistemic_immune_system` delegation eliminate `(1/2)^k` vs `runs_idle`, Hill `1024` vs `1..=16`, and $\Phi_1 = 0$ Treg divergences?
  - `RQ-EIS-03`: Does `TregSupervisor::propose_anergy` (non-mutating `AnergyProposal`, `AuthorityEffect: None`, explicit `FDP` vs optional `true_negatives` `FPR`) preserve 129-bit `BigUint` overflow safety while keeping `AuthorityCeiling::TestOnly` (`D7`) intact?
- **Concrete Decomposition Targets:**
  - From `experiments/pfp/`: `experiments/pfp/eis/` (`282` files), `experiments/pfp/pfp/domain/immune/` (`12` files), `experiments/pfp/pfp_core/immunity.py`, `immune_host.py`, `caller_feedback.py`, `exclusions.py`, `experiments/pfp/plans/03_eis_v0_migration_plan.md`, `04_eis_v0_to_v1rc_7day_plan.md`, `eis_caller_feedback_study_and_roadmap.md`, `eis_pciv_overnight_report.md`, `eis_pciv_review.md`, `experiments/pfp/docs/06_EXPANSION_PLAN_EIS.md` -> `experiments/anomalon/eis/`.
  - From `experiments/woland/`: `experiments/woland/06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md` (EIS sections), `experiments/woland/design/03_PCIV_AND_EIS_LIFECYCLE.md`, `experiments/woland/design/P3_PCIV_AND_EIS_LIFECYCLE.md` -> `experiments/anomalon/eis/`.
  - World B / World C Rust Reconciliation: `code/rust/protocol/epistemic_immune_system/` (`40` `.rs`) + `code/rust/protocol/pfp_immune/` + `code/rust/runtime/symbol_host_runtime/immune_fence.rs` vs `experiments/pfp/code/rust/core_epistemic_immune_system/` + `code/rust/anomalon/crates_rs/pfp_immune/src/lib.rs` (and `education/anomalon/003_oeeis/` + `education/anomalon/000_oepfp/lean4/ThymusScreening.lean`).
- **Open Decision Checkpoints:** `EIS-DEC-01`..`EIS-DEC-06`, `D-wo_005-1` Rows 4 & 9, `DX1` (human production signing).

---

### Topic 6: `cog_ops` — Cognitive Operations Probes, Bureaus & Woland Bout Dispatch

- **Team Charter:** Ground `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\` (`ccric_apparatus.yaml`, 4+ bureaus, `basis_manifest.json`, 5 probes, WDP mutation/budget/provenance adapters) inside `experiments/anomalon/cog_ops/`, binding it cleanly to `experiments/anomalon/woland/` (`WolandBoutRequestV1`) and `code/rust/cognitive_warfare/` / `enforcement_governance_woland.rs` without adding network sockets or self-certifying authority.
- **Falsifiable Research Questions:**
  - `RQ-COG-01`: Do all 5 `omega_engine_cognitive_operations` probes (`authority_frontmatter`, `domain_import_boundary`, `dossier_binding`, `vacuous_test`, `dispatch`) execute deterministically with `AuthorityEffect: None` and fail closed (`EXECUTION_UNAVAILABLE`) when the Woland service is absent or refuses?
  - `RQ-COG-02`: Do `PFP-IG-05..10` (`cogwar_shield.py` Claim Hygiene header + 1-to-1 exploit-countermeasure binding) and `ccric_apparatus.yaml` / `basis_manifest.json` share one non-dangling UID registry (`code/rust/cognitive_warfare/` vs `anomalon`)?
- **Concrete Decomposition Targets:**
  - From `experiments/pfp/`: `[NONE_DIRECT]` for a standalone `cog_ops` folder (cross-reference `experiments/pfp/docs/04_CRITIQUE_AND_DISSENT_RECORD.md`, `experiments/pfp/ops/adversary/`, `experiments/pfp/workflows/wf43_gate_honesty_and_answer_free_leak_audit/`) -> `experiments/anomalon/cog_ops/`.
  - From `experiments/woland/`: `experiments/woland/02_WOLAND_RETINUE_GATES_AND_TEAMWORK.md` (`cogwar_shield.py`, `PFP-IG-05..10`) + `experiments/woland/03_WOLAND_RESEARCH_PROVIDERS_AND_DIGESTION.md` (`intelligence_digestion`) -> `experiments/anomalon/cog_ops/`.
  - World B / World C Reconciliation: `code/rust/cognitive_warfare/` + `code/rust/core/contracts/enforcement_governance_woland.rs` + `education/anomalon/006_oecogops/` vs `C:\Users\a343o\source\repos\anomalon\omega_engine_cognitive_operations\`.
- **Open Decision Checkpoints:** `COG-DEC-01` (scope of porting `omega_engine_cognitive_operations` Python probes + `ccric_apparatus.yaml` into `omega_codex_1` vs keeping them linked to `code/rust/cognitive_warfare/`), `COG-DEC-02` (alignment of `PFP-IG-09` 1-to-1 countermeasure UID checks with `code/rust/checks/`).

---

### Topic 7: `operating_system` — OEOS Single FFI Seam, Encrypted Custody & Fail-Closed Sandbox

- **Team Charter:** Consolidate `experiments/pfp/ops/operating_system/` (`33` files) and `C:\Users\a343o\source\repos\anomalon\omega_engine_operating_system\` into `experiments/anomalon/operating_system/`, enforce `RULE_FFI_SEAM_ISOLATION_001` (`RustSymbolGameHost` / `SymgamHost` / `RustSandboxHost`) as the sole Python-to-Rust boundary, and audit the `omega_sandbox` divergence (`IsolationUnavailable` on both POSIX and Windows in World B vs Windows Restricted Token + Job Objects in World C).
- **Falsifiable Research Questions:**
  - `RQ-OS-01`: Can `experiments/pfp/pfp/ffi.py` (`RustSymbolGameHost`), `experiments/pfp/pfp_core/immune_host.py` (`pfp_immune`), `experiments/pfp/pfp_core/operad_ledger.py` (`pfp_operad`), and `experiments/pfp/ops/adversary/` adapters be routed through one OEOS FFI seam (`operating_system/adapters/rust_host/ffi.py`) returning `Result[..., Refusal]` (`RULE_FFI_RESULT_PARITY_001`) with zero raw `subprocess.run` leaks?
  - `RQ-OS-02`: If Windows Restricted Token + `PROC_THREAD_ATTRIBUTE_HANDLE_LIST` hardening from `C:\Users\a343o\source\repos\anomalon\omega_engine\crates_rs\omega_sandbox\src\windows.rs` is evaluated against `code/rust/protocol/sandbox/windows.rs`, does it close host credential, filesystem ACL, handle, and network leakage, or must `windows.rs` remain `IsolationUnavailable` (`W-05`)?
- **Concrete Decomposition Targets:**
  - From `experiments/pfp/`: `experiments/pfp/ops/operating_system/` (`33` files), `experiments/pfp/ops/operations/` (`55` files for ROP `Result`/`Refusal`), `experiments/pfp/pfp/ffi.py` -> `experiments/anomalon/operating_system/`.
  - From `experiments/woland/`: `[NONE_DIRECT]` for a standalone OEOS directory; extract OEOS FFI/sandbox/custody sections from `experiments/woland/05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md`, `experiments/woland/90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`, and `experiments/woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md` -> `experiments/anomalon/operating_system/`.
  - World B / World C Rust Reconciliation: `code/rust/protocol/sandbox/` + `code/rust/protocol/intelligence/` vs `code/rust/anomalon/crates_rs/omega_task_harness/` + `omega_mcp_client/` + `omega_id_run/` + `omega_context_verify/` (with `education/anomalon/008_oeos/` and `009_oeops/`).
- **Open Decision Checkpoints:** `W-05` (`omega_sandbox` `IsolationUnavailable` retention vs Restricted Token/AppContainer), `OS-DEC-01` (unifying `experiments/pfp/ops/operating_system/` onto `omega_engine_operating_system` `TaskEnvelopeV1` + DPAPI CAS custody), `OS-DEC-02` (retiring `omega_sandbox` vs `symbol_host_runtime` binary discovery drift `NATIVE_BINARY_CHANGED`).

---

## 4. Phase 2 Sequencing & Exit Gates

| Wave | Scope & Active Teams | Entry Prerequisites | Mandatory Exit Gate (Fail-Closed) |
|---|---|---|---|
| **Wave 0 — Minimal Shared Spine Lock (`wave0_spine_lock.json`)** | Maintainer + Cross-Cutting Spine Leads | Phase 1 `experiments/anomalon/` + `code/rust/anomalon/` verified + baseline `cargo test --offline` executed; human sign-off on ONLY **3 hard blockers** (`D-wo_005-1` live-workspace ownership, `W-02` 4->2 JSON cut, `W-03` World B `OBS-05`/`09`/`CHAL-09`/`#1778` + World C `live_openrouter_transport.py:9` fix). | Machine-checkable `wave0_spine_lock.json` emitted + commit-pin drift audit (`omega_codex_1@0f84e12180`, `anomalon@5b766e18`, `code/rust/anomalon/inventory.tsv`) + World B offline baseline tests passing + `live_openrouter_transport.py` import test green. |
| **Wave 1 — Parallel Pillar Decomposition (Tier 1 First, Disjoint Ownership §2.1)** | 7 Topic Teams (`woland`, `pfp`, `operads`, `pciv`, `eis`, `cog_ops` [Tier 2 scoped], `operating_system`) | `wave0_spine_lock.json` committed; topic-local decisions (`OP-DEC-*`, `EIS-DEC-*`, `PCIV-DEC-*`, `COG-DEC-*`, `W-04`/`W-05`, `DX1`, `WOL-DEC-01`/`02`) resolved per team rather than stalling all 7 streams. | Each component directory receives its disjointly owned `experiments/pfp/` & `experiments/woland/` slices without mutating `experiments/pfp/plans/` or `pfp_data/` `7/9/19` custody, defines executable interface schemas (`RuntimeRequestV2`, `ImmuneScreenPort`, `WolandBoutRequestV1`), and binds every `RQ-*` to an executable test oracle. |
| **Wave 2 — $C^1$ Seam Gluing, Negative-Control Regressions & Rust Reconciliation** | Cross-Pillar Gluing + Rust Integration Team | Wave 1 exits green; Tier 1 repairs pass before any Tier 2 promotion. | Scoped `cargo test --offline --manifest-path code/rust/Cargo.toml` passes on all repaired World B crates (`OBS-03`–`05`, `OBS-07`, `OBS-09`–`11`, `#1778`, `CHAL-07`, `CHAL-09`, `CHAL-12`); **executable negative-control suite** passes (`WF52` parity/custody check, `WF53` matched baseline check, `GUEST_SHOWCASE_V1RC.md` replay noting absent `.github/workflows/deploy_showcase_v1rc.yml` `[ABSENT_ON_DISK]`, `COPP-v2` empty-output refusal, and `omega_sandbox/tests/hostile_scripts.rs` `IsolationUnavailable` assertion); migrated `code/rust/anomalon/` crates pass `clippy -D warnings` + single-build verification. |

---

## 5. Claim Hygiene Summary

1. **What this supports:** A concrete, team-ready Phase 2 research and decomposition plan across all seven Moscow components (`woland`, `pfp`, `operads`, `pciv`, `eis`, `cog_ops`, `operating_system`), with falsifiable `RQ-*` research questions, literal decomposition maps from `experiments/pfp/` and `experiments/woland/`, World B/C Rust reconciliation targets, all six negative/null controls, and explicit human decision checkpoints.
2. **What it does not support:** That any Phase 2 decomposition, Rust crate migration out of `code/rust/anomalon/`, or human decision ruling (`D-01`..`D-05`, `D-wo_005-1`, `OP-DEC-*`, `EIS-DEC-*`, `PCIV-DEC-*`, `W-*`, `WOL-DEC-*`, `COG-DEC-*`) has been executed or ratified in Phase 1, that `RuntimeRequestV2`/`ImmuneScreenPort`/`WolandBoutRequestV1` already compile on disk, or that any workflow delivers positive empirical gains beyond its checked bounds.
3. **Narrowest defensible claim:** Under the declared inspection `Terms`, Phase 2 teams can unblock Wave 1 with 3 hard Wave-0 locks (`wave0_spine_lock.json`), decompose `experiments/pfp/` and `experiments/woland/` under a disjoint file-level ownership matrix into `experiments/anomalon/` across three gated waves (`Wave 0 -> Wave 1 -> Wave 2`), and enforce Tier 1/Tier 2 empirical gating plus executable negative-control regressions with zero premature Phase 1 file moves.
4. **Next test needed:** Sign off on the 3 Wave-0 blockers (`D-wo_005-1`, `W-02`, `W-03`), repair `live_openrouter_transport.py:9`, generate `wave0_spine_lock.json`, and run the Wave 0 offline `cargo test --offline --manifest-path code/rust/Cargo.toml` suite before launching Wave 1 decomposition.
