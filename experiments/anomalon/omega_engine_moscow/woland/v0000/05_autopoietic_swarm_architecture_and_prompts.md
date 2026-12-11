# 05 — Unified Autopoietic Swarm Architecture, Exploration Strategy & Deep-Dive Prompts

**AuthorityEffect:** None.  
**Date:** 2026-12-06  
**Baselines Referenced:**
- **`[ANOMALON_1ccfd859cc]`**: `C:\Users\a343o\source\repos\anomalon` on branch `fix/reconcile-local-wip-security-ea049b0a` @ `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e` (reconciled local security/custody WIP onto `ea049b0a`; inspected read-only).
- **`[CODEX_PFP_d8260ceb]`**: `experiments/pfp/` (`workflows/wf01`–`wf57`, `eis/`, `pciv/`, `operads/`, `pfp/`, `pfp_core/`, `code/rust/`, `lean4/`).
- **`[CODEX_WOLAND_REVIEW]`**: `experiments/woland/` (`00_INDEX.md`, `01`–`08`, `90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`, `FILE_COVERAGE_LEDGER.md`, committed on `docs/woland-retinue-review` @ `f51ae1603a`).
- **`[FROZEN_V0.0RC]`**: `experiments/woland/_archive/` (15 files, 364,086 bytes; preserved read-only and unmodified).

**Scope Fence:** Every symbol, path, schema ID, constant, and workflow ID in this document is tagged as one of:
- **`[EXISTING_OBSERVED]`**: Directly verified on disk in `[ANOMALON_1ccfd859cc]`, `[CODEX_PFP_d8260ceb]`, or `[CODEX_WOLAND_REVIEW]`.
- **`[PROPOSED_DESIGN]`**: Target recomposition topology, consolidation plan, exploration protocol, or prompt specification not yet implemented as a single unified target.
- **`[OPEN_RESIDUAL]`**: Known limitation, stub, divergence, or unverified gap retained explicitly without omission.

---

### Claim Hygiene Summary

1. **What this design supports:**
   - A source-grounded `[PROPOSED_DESIGN]` unifying the five autopoietic pillars — Modern Symbol Game (`PFP`), Exact Colored Operads, Prompt Civilization (`PCiv`), Epistemic Immune System (`EIS`), and Discrete Deformation Calculus (`DDC`) / $C^0 \to C^k$ Prime Algorithms / Woland Host — onto single-owner Rust execution and verification crates (`omega_symbol_game`, `omega_woland`, `omega_wdp`, `omega_epistemic_immune_system`, `omega_prompt_civilization`, `pfp_operads`, plus a proposed `omega_retinue_specs` leaf crate) paired with `omega_context_verify`, `omega_sandbox`, and thin Python presentation SDKs.
   - An explicit separation between **Loop A (LLM-Assisted Execution & Discovery)** and **Loop B (LLM-Free Autopoietic Solving & Learning)** under `AuthorityEffect: None`, declared `Terms`, and the human promotion firewall (`Stage10Response.authorized_by: Literal[None]`).
   - A rigorous trade-off comparison between monolithic, siloed, and staged-hybrid exploration strategies, plus six copy-pasteable `SPK-001`-structured prompts grounded in verified schemas and crates.
2. **What this design does not support:**
   - Neither executed post-consolidation test passes in `[ANOMALON_1ccfd859cc]`, automated theorem-proving soundness across general domains, nor empirical delivery improvements from offline EIS/PCIV replay.
   - Bounded/negative empirical controls remain active: in `[WF52]` (`experiments/pfp/workflows/wf52_finite_qm_benchmark/README.md`), 24 live runs (`USD 0.055614`) peaked at `88/100` while retaining math errors and carrying `NATIVE_BINARY_CHANGED` custody drift; in `[WF53]` (`experiments/pfp/workflows/wf53_industry_replacement_benchmark/README.md`), offline context reduction (`4`–`11x` estimated tokens) yielded `0` delivery delta under `TwoSignalDangerGate`; in `omega_engine_woland/documentation/absorbed_swarm_experiments.md` (R2–R4), in-prompt mathematical guidance showed `-0.001` delta vs `+0.268` for deterministic host enforcement; and `template_operad_compressed.yaml` (`7/7` stored lexical flags, `14.30x` input-token ratio) records non-semantic lexical checks only.
3. **Narrowest defensible claim:**
   - Existing `[EXISTING_OBSERVED]` crates in `[ANOMALON_1ccfd859cc]` already contain the sovereign primitives required for both LLM-assisted proposal mediation and LLM-free exact solving/rule mining, while remaining split across four JSON encodings, four immune engines, three research stacks, four operad crates, and a 36-file gate YAML duplicate; consolidating those seams via Option 1 (`omega_symbol_game` unified daemon + isolated `omega_context_verify`) and exploring the pillars via a **Staged Hybrid Protocol** (shared contract lock -> parallel pillar deep-dives -> cross-pillar $C^1$ seam gluing) eliminates observed Local-Green/Global-Red drift risks without exceeding context saturation limits.
4. **Next verification/test needed:**
   - Run `cargo test --offline` across `omega_contracts`, `omega_policy`, `omega_sandbox`, `omega_context_verify`, `omega_symbol_game_runtime`, `omega_symbol_game`, `omega_woland`, `omega_epistemic_immune_system`, `omega_prompt_civilization`, `omega_wdp`, and `pfp_operads` on `[ANOMALON_1ccfd859cc]`; execute Prompt 0 to freeze the $C^0$ wire/term spine before running Prompts 1–4 and the Prompt 5 seam-gluing audit.

---

## 1. Reconciled Baseline & Concrete Remaining Decomposition Cuts

### 1.1 Reconciled Security/Custody Baseline (`[ANOMALON_1ccfd859cc]`)

`[EXISTING_OBSERVED]` As verified on disk (`git -C C:\Users\a343o\source\repos\anomalon rev-parse HEAD` = `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e`, branch `fix/reconcile-local-wip-security-ea049b0a`), the prior `[LOCAL_WIP]` security and custody hardening referenced in [../90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](../90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) Section 4.2 is now reconciled onto `ea049b0a`:
- **Process & Replay Isolation:** `omega_sandbox/src/windows.rs` implements Windows Restricted Token + Job Object + `PROC_THREAD_ATTRIBUTE_HANDLE_LIST` spawning, while `omega_sandbox/src/posix.rs` fails closed (`SandboxOutcome::IsolationUnavailable`) rather than running unrestricted child processes. `omega_context_verify/src/lib.rs` performs empty-environment (`command.env_clear()`) replay with `ParentDir` path-traversal rejection and Ed25519 DSSE signature checking (`Ed25519RecordKey`).
- **Lean & Challenge Custody:** `omega_symbol_game_runtime/src/lean_verify.rs` enforces non-droppable `MANDATORY_FORBIDDEN_CONSTRUCTS`, and `omega_symbol_game/src/challenge.rs` binds `hidden_case_manifest_sha256`.
- **Policy & Keyed Attestation:** `omega_policy` / `omega_contracts` enforce HMAC `EvaluatorKeyStore`, `&TrustStore` + `modified_paths_digest`, and non-`Clone` `SingleUseStepPermit`.

### 1.2 Concrete Remaining Decomposition Cuts (Grounded in `90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`)

Even after the `1ccfd859cc` security reconciliation, `[EXISTING_OBSERVED]` structural duplication across `anomalon` must be cut cleanly along five single-owner boundaries (`[PROPOSED_DESIGN]`):

| Cut ID | `[EXISTING_OBSERVED]` Duplication / Split | `[PROPOSED_DESIGN]` Single-Owner Target | Governing Seam / Constraint |
|---|---|---|---|
| **Cut 1 (JSON & Dispatch)** | **4 canonical JSON encodings** (`omega-sorted-json-no-float-v1`, `omega-canonical-v1`, RFC 8785 `JCS`, Python `sorted_ascii_json`) + dual dispatchers (`RUNTIME_ACTIONS` in `omega_symbol_game/src/invoke.rs` vs multiplexed `woland_support`, `woland_domain`, `woland_bout`, `/v1/context/*`) + generic `{"type": "object"}` schemas in `mcp.rs`. | **2 JSON encodings** (`omega-canonical-v1` for exact rational/domain digests + RFC 8785 `JCS` for external/wire canonicalization, keeping `sorted_ascii_json` strictly as a versioned decoder for legacy Python fixture replay) + **1 typed `RUNTIME_ACTIONS` v2 dispatcher** (`RuntimeRequestV1`, `RuntimeOutcomeV2`, `RuntimeRefusalV1`) with build-generated per-action `--mcp` JSON Schemas. | `omega_symbol_game/src/daemon.rs` (`run_daemon_loop`) already wraps `dispatch_runtime_request_v2` with `request_id_sha256`, `input_digest`, and `binary_sha256` custody fields. |
| **Cut 2 (Immune Consolidation)** | **4 immune engines**: (1) `omega_epistemic_immune_system` (24 Rust) + `omega_engine_epistemic_immune_system` (289 Python); (2) `experiments/pfp/eis/`; (3) legacy `omega_engine_pfp/domain/bounded_contexts/governance/immune/` (divergent Signal-2-alone `DEFENSIVE_LOCKDOWN` violating two-signal independence); (4) `pfp_operads/src/families/immune.rs` + `omega_prompt_civilization/src/immune/` + `pfp_immune` CLI. | **1 immune engine**: `omega_epistemic_immune_system` (Rust core) + thin Python pharmacy/catalog port (`omega_engine_epistemic_immune_system`). Retire legacy `omega_engine_pfp/.../immune/`; merge `pfp_immune` CLI and `omega_prompt_civilization/src/immune/` into `omega_epistemic_immune_system`; replace `pfp_operads/src/families/immune.rs` via `omega_symbol_game` Option 1 consolidation; remove the dead `_exact: bool` toggle in `clonal_selection.rs:196, 267`, wire/audit the unread `DetectorRule.affinity_score` (`Fraction`/`BigRational`) tally, and update stale prose in `oeeis_residual_obligations.md:38-46`. | Matzinger two-signal conjunction (`TWO_SIGNAL_COLLAPSE` guard), `ThymusGate` SHA-256 self-panel, exact `BigRational` Hill (`1..=16`), and 129-bit `BigUint` Treg FDP (`<= 1/10`, `min_samples=10`) remain invariant. |
| **Cut 3 (Research Stacks & Providers)** | **3 research stacks** (OEARS `domain/research/`, `WF_RESEARCH_PFP` `use_cases/researcher/`, `use_cases/research_swarm/` / `RepoWideCodaLggrAuditor`) + **4 Python provider facades** (`OearsLlmGateway`, `LlmGateway`, `OpenRouterBackend`, `SakanaOpenRouterAdapter`) + `teamwork/` monoliths (`>200` private `_` cross-imports). | **1 parametric Rust swarm kernel**: `omega_woland::stage` + `omega_woland::research_loop` (`BudgetLedger`, `RoutingTerminal`), parameterized by `SwarmSpecialization` (`11` `PortName`s, `7` `ACTS`) and `StageController` specs; **1 Python provider boundary** (`CompletionService` -> `provider_http_file`) backed by `omega_woland::providers::VerifiedHttpClient` (`reqwest` sole owner); fail-closed `DualWitnessCertificate.receipt_hash()` (removing `blake3 -> sha256` fallback). | `OmegaEngineWolandSwarm` (`use_cases/base_swarm/woland_swarm.py`) already holds `WolandSpineV1` ports; deleting `runtime.py:1242` import-time wiring prevents hidden side effects. |
| **Cut 4 (Declarative Specs & Leaf Crate)** | **36-file byte-identical gate YAML duplicate** (`omega_engine_woland/the_master_and_margarita/gates/` vs `omega_engine_pfp/infrastructure/yaml/gates/`) + **12** `type_register/` name collisions + cross-repo relative `include_bytes!` in `omega_woland` (`primary_gates.rs`, `intergates.rs`, `scene_plan.rs`), `omega_contracts/build.rs`, and `omega_symbol_game`. | **1 declarative spec bundle** consumed by a dedicated leaf Rust spec crate (`omega_retinue_specs`, `[PROPOSED_DESIGN]`), resolving the 12 `type_register/` collisions and `PFP-07-THE-MASTER` vs `PFP-07-MASTER` drift. | **Rebuild Warning:** Do NOT add prompt/gate/persona assets to `omega_contracts/build.rs`; `omega_contracts` sits upstream of `omega_certifiers`, `omega_state`, `omega_context_verify`, `omega_mub`, and `omega_id_run`. |
| **Cut 5 (Operad Crates & Families)** | **4 operad Rust crates** (`omega_operad_canon`, `omega_operad_theory`, `omega_operads`, `pfp_operads`) where `pfp_operads` depends only on `omega_operad_canon`, plus **3** pure-Python `WorkflowFamily` classes (`WF19`, `WF41`, `WF51` in `layer7.py`) alongside `42` `HostedFamily` + `3` CLI-backed (`WF55`–`WF57`). | **Consolidated operad ownership**: `omega_operad_canon` (closed 10-colour canon + `DdcOp`) -> `omega_operad_theory` (5-tier formal algebra + `kernel/`) -> unified `omega_operads` / `pfp_operads` execution library embedded inside `omega_symbol_game` (with `D-wo_005-1` versioned adapter boundary if `proposal_fidelity_protocol_pfp` owns operad/EIS/PCIV crates), and port `WF19`, `WF41`, `WF51` onto hosted/CLI execution (`48/48`). | Preserves `OperadColour` <-> `PromptColour` <-> `AdmittedColour` closed catalog `Terms` via `admit_colour` (`UNDECLARED_COLOUR`). |

---

## 2. Unified Recomposed Autopoietic Swarm Architecture (`[PROPOSED_DESIGN]`)

### 2.1 End-to-End 5-Layer Sovereignty Topology

Following Recommendation Option 1 from [../90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](../90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md) Section 5.2, the recomposed Autopoietic Swarm consolidates the runtime onto **one unified Rust host daemon (`omega_symbol_game` `invoke-daemon` + `--mcp`)** paired with **one isolated offline replay verifier (`omega_context_verify`)** and **OS-level process sandboxing (`omega_sandbox`)**, keeping Python strictly as a thin, zero-LLM-socket presentation/orchestration layer (`AuthorityEffect: None`):

```text
+======================================================================================+
| LAYER 5 — Thin Python Presentation, Retinue Orchestration & Human Promotion Firewall |
|  AuthorityEffect: None | Zero ambient LLM sockets | No auto-ACCEPT / auto-PROMOTED |
|  - omega_engine_woland/ (OmegaEngineWolandSwarm, thin decomposed teamwork slices)    |
|  - omega_engine_pfp/ (CQRS/CLI, level_engine, reach, Stage10Response.authorized_by   |
|    : Literal[None], AuthorizationReceipt deny-only P3-07D)                           |
|  - omega_engine_epistemic_immune_system/ (pharmacy catalog UI + human applier CLI)   |
|  - omega_engine_prompt_civilization/ (genealogy views, Socratic elenchus PRIME_00-09)|
+==========================================+===========================================+
                                           |
          NDJSON v2 / --mcp (Typed RUNTIME_ACTIONS + per-action JSON Schema)
          [omega-canonical-v1 + RFC 8785 JCS; RuntimeRequestV1 -> RuntimeOutcomeV2]
                                           v
+======================================================================================+
| LAYER 2 — Sovereign Execution Daemon, Transport & Isolation (Rust)                   |
|  Unified Binary: omega_symbol_game (invoke.rs, daemon.rs, mcp.rs, server.rs,         |
|  woland_host.rs, challenge.rs)                                                       |
|  - Parametric Swarm Kernel: omega_woland (stage/, research_loop/, specialization.rs) |
|  - Sole Outbound HTTP & Billing: omega_woland::providers::VerifiedHttpClient         |
|    (reqwest + Policy::none) + BudgetLedger (never-reset microUSD reservations)       |
|  - Isolated Untrusted Execution: omega_sandbox (windows.rs Restricted Token + Job    |
|    Object; posix.rs fail-closed IsolationUnavailable)                                |
|  - Leaf Spec Asset Crate [PROPOSED_DESIGN]: omega_retinue_specs (36 gate YAMLs,      |
|    11 stages, 20 modes, type_register — decoupled from omega_contracts/build.rs)     |
+==========+===============================+===============================+===========+
           |                               |                               |
           v                               v                               v
+---------------------+   +---------------------------------+   +----------------------+
| LAYER 1 — Contracts |   | LAYER 3 — Exact Math, WDP &     |   | LAYER 4 — Autopoietic|
| & Replay Custody    |   | Cohomological Prime Infrastructure|   | Learning & Immunity  |
| - omega_contracts   |   | - omega_kernel / number_theory  |   | - pfp_operads +      |
|   (build.rs BCNF)   |   |   linear_algebra / functional   |   |   omega_operad_canon |
| - omega_policy      |   | - omega_homology / holonomy /   |   |   + omega_operad_    |
|   (HMAC KeyStore,   |   |   sheaf_theory / higher_cat     |   |   theory (5 tiers)   |
|   TrustStore)       |   | - omega_epk (LGGR I-VI, Q rank) |   | - omega_epistemic_   |
| - omega_certifiers  |   | - omega_wdp (DDC, degree_tower, |   |   immune_system      |
| - omega_replay      |   |   Prime -1/000/001/002, CODA)   |   |   (Thymus, 2-Signal, |
|   (T3Verifier)      |   | - omega_solvers / alpha_engine  |   |   Hill Q, Treg BigU) |
| - omega_context_    |   |   (HostOnly exact LP/Farkas/SAT)|   | - omega_prompt_civ*  |
|   verify (0 reqwest,|   +---------------------------------+   |   + workbench        |
|   empty env replay) |                                         |   (Genome, 2-Graph,  |
+---------------------+                                         |   Lamarck, Pareto,   |
                                                                |   ExactPageRank 17/20|
                                                                +----------------------+
```

#### Exact-Rational vs. Non-Authoritative `f64` Boundary & Human Promotion Firewall

| Domain / Signal | Authoritative Exact Representation (`[EXISTING_OBSERVED]`) | Non-Authoritative / Diagnostic Only (`[OPEN_RESIDUAL]` or Bounded) |
|---|---|---|
| **Cohomology & DDC Residuals** | `BigRational` / `Rational64` / `GF(2)` (`Phi1`, `Gamma2`, `Xi`, `parse_fraction_str`, `LGGR` rank over `BigRational`) | `omega_engines::obstruction_runtime`, `adequacy.rs` (never returns `Adequate`), `prompt_density.rs` (`f64` spectrum; stripped before PFP digesting) |
| **EIS Quorum, Treg & Clonal** | `BigRational` Hill (`1..=16`, `MAX_EXACT_BITS = 256`), 129-bit `BigUint` Treg cross-multiplication (`<= 1/10`), `DetectorRule.affinity_score` (`Fraction` in `value_objects.py:310-339`; `BigRational` in `clonal_selection.rs:140-211`; `i64`/`BigRational` in `omega_prompt_civilization/src/immune/clonal.rs`) | `omega_epistemic_immune_system::host_checks` / `adequacy.rs` diagnostic `f64`; dead `_exact: bool` (`exact_boost`) parameter in `clonal_selection.rs:196, 267` + unread `affinity_score` tally + stale `oeeis_residual_obligations.md:38-46` prose (`[OPEN_RESIDUAL]`) |
| **PCiv Selection & Ranking** | `PromptFitnessV1` non-scalarized Pareto fronts, `ExactPageRankSolverV1` (`DEFAULT_ALPHA = 17/20`), `LamarckianMutationReceiptV1` `(1/2)^d` | Legacy float scalarization (`FORBIDDEN`), `PromptMaturity::Unmeasured` |
| **Promotion Authority** | Human-only offline promotion (`HumanAdmissionApplierV1`, `OperandStatus::Promoted`, `CustodyTier::Admitted`) | All agent/LLM/daemon outputs (`AuthorityEffect: None`, `Stage10Response.authorized_by: Literal[None]`, `AuthorizedBy::None`) |

---

### 2.2 Two Closed Autopoietic Loops (With LLM & Without LLM)

The recomposed swarm operates two coupled closed loops that share exact Rust verification, `DdcTrace` custody, and `SkillOperandV1` / `PromptGenomeV1` artifacts without ever granting execution or promotion authority to unverified LLM output:

```text
  ======================================================================================
  LOOP A: LLM-ASSISTED EXECUTION & DISCOVERY (Untrusted Proposer + Sovereign Host)
  ======================================================================================
  [1. Assemble] PCiv (PromptGenomeV1, ProtectedSpanV1 locked, 60/30/10 reserve)
             + Operads (select_operands_for_injection: Promoted-only, <=3, <=1200 tok)
             + PFP (P* / CompactContextV1 <=1300 chars / mss-boundary-v1 / 20 Modes)
       |
       v  PreparedTaskTurn::prepare (HIDDEN_KEYS stripped, FORBIDDEN_AUTHORITY_FIELD refused)
  [2. Dispatch] omega_woland::providers::VerifiedHttpClient + BudgetLedger (reserve -> settle)
       |        (zero ambient Python sockets; binary_sha256 + input_digest bound)
       v  Untrusted LLM Proposal (AuthorityEffect: None)
  [3. Screen]  omega_symbol_game_runtime::pfp_task_turn::check + prompt_artifact::validate
             + EIS ThymusGate (self-panel SHA-256) + TwoSignalDangerGate (Signal 1 AND host Signal 2)
       |
       v  (No model self-certification; TWO_SIGNAL_COLLAPSE refuses model Signal 2)
  [4. Verify]  omega_wdp / omega_epk / omega_solvers Exact Rust Solver + DDCTapeDFA
             + Prime 000 (admit) -> Prime 001 (TransportStatus::Proposed) -> Prime 002 (StepPermit)
       |
       +---> [Phi1 == 0 AND Gamma2 == 0 AND StepPermit Discharged] ---> Sealed RunFolderV1
       |
       +---> [Obstruction Remains: Phi1 > 0 OR Gamma2 > 0 (Witness Dominance)]
                 |
                 v  [5. Capture & Mine as CANDIDATE Only (AuthorityEffect: None)]
                 +-- DdcMotifLedgerV1 (mine_ddc_ngrams, n <= 6) + MoveNetwork (FutileCycle)
                 +-- SkillOperandV1 (status = Candidate, replay_evidence_hash)
                 +-- LamarckianMutationReceiptV1 (1 <= d <= 10, weight (1/2)^d; else CemeteryHeadstoneV1)
                 +-- DetectorRule (CANDIDATE, EPIC-OE-PHARMACY-001 >=2 distinct observation_digests)
                 |
                 v  [HUMAN PROMOTION FIREWALL: Stage10Response.authorized_by = None]
                 +-- Explicit Human Review Packet Only (NO automated Candidate -> Promoted)

  ======================================================================================
  LOOP B: LLM-FREE AUTOPOIETIC SOLVING & LEARNING (HostOnly Exact Substrate)
  ======================================================================================
  [1. Host Solve] HostOnly (omega_wdp, omega_solvers, omega_functional, alpha_engine, coda_gtla)
                + DDCTapeDFA (LegacyV1 / OearsV1 / ExperimentalZV1)
       |
       v
  [2. Operadic Composition] Promoted SkillOperandV1 + OperadTree (graft o_i, NullTree ideal)
                + OperationalWorkflowQuotient (collapse A o A = A, preserve A o B != B o A)
                + omega_woland_bench::learn::reuse (relation_roles disguised-carrier rewrite)
       |
       v
  [3. Whole-Corpus Mining] self_digestion.py (0 counterexamples across corpus, >=2 distinct runs)
                + omega_woland_bench::learn::mine (Thymus self_panel + ADMISSION_RULE_A_SHA256)
                + omega_context_verify (Mode::Historical / CrossVersion, empty env, 0 reqwest)
       |
       v
  [4. Evolutionary Selection] LineageGraphV1 (InheritanceEdgeV1 only; RetrievedPrecedent skipped)
                + PromptFitnessV1 (Pareto non-dominated front; 0 credit on syntax-only refusals)
                + ExactPageRankSolverV1 (BigRational, alpha = 17/20) -> 60/30/10 PopulationPolicyV1
```

#### Key Cross-Subsystem Handoff Contracts Across Loop A & Loop B

1. **PFP $\leftrightarrow$ Operads:** `PreparedTaskTurn` emits `CompactContextV1` (`COMPACT_CHAR_BUDGET = 1300`) and `mss-boundary-v1` byte-exact non-overlapping spans (`task`, `constraint`, `context`, `output`, `unresolved`). `mining::mining` enforces `NUMERICAL_GUIDANCE_FORBIDDEN` (zero `\d` digits outside verbatim `Quote.found_in`), while `select_operands_for_injection` binds at most `3` `OperandStatus::Promoted` operands (`<= 1600` bytes each, `<= 400` tokens each, `<= 1200` total tokens).
2. **Operads $\leftrightarrow$ PCiv/EIS:** Every `SkillOperandV1` and `PromptGenomeV1` carries `ProtectedSpanV1` spans whose byte ranges `PromptMutationEngineV1::apply_mutation` refuses to mutate (`PROTECTED_SPAN_MUTATION_REFUSED`). All newly mined rules (`self_digestion.py`, `farm_candidate`, `mine.rs`) enter as `CANDIDATE` / `Unadmitted` and pass `ThymusGate` (`MAX_SAFE_PATTERN_CHARS = 256`) before human review.
3. **PCiv/EIS $\leftrightarrow$ DDC/Woland:** `OmegaEngineWolandSwarm` routes through `WolandSpineV1` (`BoutExecutionPort`, `CodaEvaluationPort`, `LggrGluingPort`, `ImmuneAntibodyPort`, `PromptGenealogyPort`, `AntiSkillGatePort`, `SgtTurnPort`, `EnvelopeStorePort`). `TwoSignalDangerGate` requires both Signal 1 and an independent host Signal 2 (`NonZeroDualityGap`, `FloatInExactChannel`, `InvalidSignature`, `BoundaryLeakageDetected`, `TestRegressionObserved`, `UnmechanizedProofClaim`, `AdversarialPromptInfiltration`), while `omega_woland::research_loop::routing::route` projects 11 host `Disposition`s onto `RoutingTerminal` without discarding the full pre-projection loss (`projection_is_lossy`).
4. **Loop B $\to$ Loop A Feedback:** Only human-promoted `OperandStatus::Promoted` artifacts, `CustodyTier::Admitted` genomes, and `oewas.typed-capability.v1` lessons validated across `>= 2` runs with `0` counterexamples re-enter Loop A's assembly step (`[1. Assemble]`); relapsed candidates are buried as `CemeteryHeadstoneV1` and blocked at `RuntimeTransitions::screen_candidate_regressions` (`WOLAND_KNOWN_REGRESSION`).

---

## 3. Direct Answer: Should We Explore These Topics Separately or All Together?

### 3.1 Explicit Recommendation: **Staged Hybrid Protocol** (Neither Pure Monolith nor Pure Silos)

**Direct Answer:** Do **not** explore all five pillars in a single monolithic prompt, and do **not** launch purely isolated per-topic prompts without a shared contract lock and gluing audit. Use a **3-Phase Staged Hybrid Protocol**:
1. **Phase 0 (Contract-First Shared Spine — 1 Prompt):** Lock shared invariants (`AuthorityEffect: None`, `Terms`, the 2 canonical JSON encodings, `RUNTIME_ACTIONS` v2 wire, `OperadColour`/`DdcOp` closed enums, exact `BigRational` vs `f64` boundary, and human promotion firewall).
2. **Phase 1 (Parallel Deep-Dives — 4 Separate Prompts, Bound to Phase 0):** Explore/design/implement each pillar deeply (Pillar 1 PFP, Pillar 2 Operads, Pillar 3 PCiv/EIS, Pillar 4 DDC/$C^0 \to C^k$/Woland) inside its single-owner crate/module scope without saturating context across unrelated domains.
3. **Phase 2 (Cochain-Gluing Integration Check — 1 Prompt):** Replay the outputs of Prompts 1–4 across shared seams (`WalGluingLedger`, `omega_epk` LGGR checks) specifically hunting **Local-Green / Global-Red (`LGGR`)** contradictions before sealing any code or spec.

### 3.2 Rigorous Architectural Trade-Off Matrix

| Dimension | (A) Monolithic All-Together Prompt | (B) Purely Separate Siloed Prompts | (C) **Staged Hybrid Protocol (Recommended)** |
|---|---|---|---|
| **Context Density & Attention Budget** | **Poor:** Combining 56 Rust crates, 11 PFP stages, 20 modes, 5-tier operads, PCiv two-graph lineage, 4 EIS mechanisms, DDC 8-letter algebra, and Prime Triad exceeds useful attention density; matches `omega_prompt_workbench::quantum` density collapse and `WF53` token-bloat failure modes. | **High locally:** Each prompt stays focused on 1–3 crates and exact file schemas. | **High locally + bounded globally:** Phase 0 spine stays compact (`CompactContextV1` posture); each Phase 1 prompt fits inside a single bounded context. |
| **Cross-Domain Seam Drift (`LGGR` Risk)** | **Moderate-to-High (silent):** Model tends to invent bridge types or blur `AuthorityEffect: None` boundaries under cognitive overload. | **Severe (observed in `anomalon`!):** Purely separate development already produced **4 split immune engines**, **4 operad crates** (`pfp_operads` decoupled from `omega_operads`), **4 canonical JSON encodings**, **12 `type_register/` collisions**, and **36 duplicate gate YAMLs**. | **Controlled by construction:** Phase 0 fixes the $C^0$ shared spine (`Terms`, wire schemas, closed colour/op sets); Phase 2 explicitly computes the $C^1$ gluing residual across seams. |
| **Empirical Failure Modes Mitigated** | Fails on `DetectRepairCoupling`, schema laundering, and partial recall of negative controls (`WF52`, `WF53`, R2–R4). | Fails on `Local-Green / Global-Red` (`omega_epk`): every local pillar passes unit checks while global composition refuses or diverges (`DEFENSIVE_LOCKDOWN` vs `DIAGNOSTIC_ONLY`). | Mirrors the system's own `derive_role_directives` (`HOLD_CANONICAL_INTERFACE` upstream / `ALIGN_TO_UPSTREAM_SCHEMA` downstream) and `C^0 -> C^1` gluing (`WalGluingLedger`). |
| **Falsifiability & Reproducibility** | Hard to isolate which constraint change caused a regression (`5` pillars moving at once). | Easy to test locally, unable to falsify end-to-end Loop A/B handoffs until late integration. | Every Phase 1 prompt has local falsifiers; Phase 2 has explicit cross-pillar seam falsifiers (`Prompt 5`). |
| **Parallelism & Latency** | Serial, high-latency, prone to truncation. | Parallel, but requires expensive post-hoc reconciliation. | **Parallel Phase 1** (Prompts 1–4 run concurrently against frozen Phase 0 contract) + single fast Phase 2 gluing check. |

### 3.3 Why This Strategy Mirrors the Codebase's Own Mathematics

The exploration strategy is isomorphic to the codebase's own $C^0 \to C^1$ cohomological gluing architecture:
- **Prompt 0** establishes the $0$-cochain section ($C^0$): shared `Terms`, closed enum alphabets (`OperadColour`, `DdcOp`, `Disposition`, `FailureClass`), canonical serialization (`omega-canonical-v1`, `JCS`), and `AuthorityEffect: None`.
- **Prompts 1–4** compute local sections $s_i \in C^0(U_i)$ over disjoint open covers $U_1$ (PFP), $U_2$ (Operads), $U_3$ (PCiv/EIS), and $U_4$ (DDC/$C^k$/Woland).
- **Prompt 5** evaluates the Čech coboundary $(\delta s)_{ij} = s_j|_{U_i \cap U_j} - s_i|_{U_i \cap U_j} \in C^1$ (`WalGluingLedger::check_presheaf_gluing`, `omega_epk` LGGR I–VI). Whenever $(\delta s)_{ij} \neq 0$, the obstruction is localized to the exact seam $U_i \cap U_j$ rather than restarting all five pillars.

---

## 4. Six Ready-to-Run Deep-Dive Prompts (`SPK-001` / PFP-Structured)

Each prompt below is copy-pasteable, self-contained, grounded in `[ANOMALON_1ccfd859cc]` / `[CODEX_PFP_d8260ceb]`, enforces `AuthorityEffect: None` and `Terms`, avoids all 14 forbidden hype tokens in `PfpClaimHygiene`, and requires a `PromptResponsePayload`-aligned output (`narrowest_defensible_thesis`, `evidence_scope`, `next_concrete_test`, `process_integrity`, and explicit refusal paths).

### 4.1 Prompt 0 — Shared Spine & Contract Lock (`C^0` Invariants)

```yaml
policy_id: SPK-001
authority_effect: None
prompt_id: PROMPT_0_SHARED_SPINE_LOCK
generation_id: 0
terms:
  holds_on:
    - "C:\\Users\\a343o\\source\\repos\\anomalon @ 1ccfd859cc (read-only unless explicitly targeted in implementation phase)"
    - "experiments/woland/90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md"
    - "omega_engine_pfp/infrastructure/yaml/pfp_data_types.yaml"
    - "omega_engine/crates_rs/omega_symbol_game/src/{invoke.rs,daemon.rs,mcp.rs}"
    - "omega_engine/crates_rs/omega_contracts/build.rs"
  non_authority_rule: "All outputs are untrusted design/specification proposals (AuthorityEffect: None). Never promote a candidate to PROMOTED or ACCEPT."
objective: >
  Lock the shared C^0 cross-pillar contract spine before running Pillar 1-4 deep-dives so all downstream
  prompts share identical wire schemas, closed vocabularies, exact-rational vs f64 boundaries, and single-owner crate assignments.
required_inspections:
  - "omega_engine/crates_rs/omega_symbol_game/src/invoke.rs (RUNTIME_ACTIONS, RuntimeRequestV1, RuntimeOutcomeV2, RuntimeRefusalV1, InputBinding)"
  - "omega_engine/crates_rs/omega_symbol_game/src/daemon.rs & mcp.rs"
  - "omega_engine/crates_rs/omega_contracts/build.rs (verify rebuild impact boundary)"
  - "omega_engine/crates_rs/omega_operad_canon/src/lib.rs (OperadColour, DdcOp)"
  - "omega_engine_pfp/infrastructure/yaml/pfp_data_types.yaml (SPK-001, AuthorityEffect, EvaluationStatus)"
tasks:
  1: "Define the exact consolidation cut from 4 JSON canonicalizations (omega-sorted-json-no-float-v1, omega-canonical-v1, RFC 8785 JCS, Python sorted_ascii_json) down to 2 (omega-canonical-v1 + JCS), specifying the versioned legacy replay decoder boundary."
  2: "Specify the RuntimeRequestV2 / RuntimeOutcomeV2 / RuntimeRefusalV1 envelope contract retiring woland_support multiplexed dispatch and replacing generic {'type': 'object'} schemas in mcp.rs with build-generated per-action JSON Schemas."
  3: "Design the leaf spec crate (omega_retinue_specs) that absorbs the 36 duplicate gate YAMLs, 11 stages, 20 modes, and type_register (resolving the 12 name collisions and PFP-07-THE-MASTER vs PFP-07-MASTER drift) WITHOUT modifying omega_contracts/build.rs."
  4: "Publish the frozen C^0 Shared Contract Table (exact field names, refusal codes, exact BigRational vs f64 demarcation, and Terms invariants) to be pasted verbatim into Prompts 1-4."
refusal_paths:
  - "If any cited symbol or path is absent on disk, stop and emit MISSING_SOURCE_SYMBOL with exact path."
  - "If a proposed cut weakens omega_context_verify zero-reqwest isolation or omega_contracts compile-time BCNF checks, emit CONTRACT_BOUNDARY_REGRESSION."
output_contract:
  derived_under_policy: SPK-001
  required_sections:
    - "summary: {narrowest_defensible_thesis, evidence_scope, next_concrete_test}"
    - "process_integrity: {seed_allows_theory_refutation, detected_prompt_biases, should_continue}"
    - "frozen_c0_contract_table"
    - "leaf_spec_crate_boundary"
    - "falsifiable_gate_checks"
```

### 4.2 Prompt 1 — Modern "Symbol Game" (PFP) & $L_1$-Sparse Mistake Mining

```yaml
policy_id: SPK-001
authority_effect: None
prompt_id: PROMPT_1_MODERN_SYMBOL_GAME_PFP
generation_id: 0
depends_on_c0_spine: PROMPT_0_SHARED_SPINE_LOCK
terms:
  holds_on:
    - "omega_engine_pfp/infrastructure/yaml/{pfp_data_types.yaml,stages/controller.yaml,modes/modes_manifest.yaml,rewriting/rewriting_types.yaml,contracts/pfp_stage_transition_contract.yaml}"
    - "omega_engine/crates_rs/omega_symbol_game_runtime/src/{pfp_task_turn.rs,prompt_artifact.rs,driver.rs,pfp_gate/,rewriting/}"
    - "omega_engine/crates_rs/pfp_operads/src/{mining.rs,grounding.rs,families/sealed.rs}"
    - "omega_engine/crates_rs/omega_woland_bench/src/"
    - "omega_engine_pfp/{projection.py,shelf.py,gate.py,domain/bounded_contexts/symbol_game/stages/stages.py}"
    - "experiments/pfp/{workflows/wf52_*,workflows/wf53_*,workflows/wf54_*,pfp_core/llm_mechanisms.py}"
  empirical_baselines_retained:
    - "WF52: 24 live runs peaked at 88/100 with math errors retained + NATIVE_BINARY_CHANGED drift."
    - "WF53: 4-11x token reduction yielded 0 offline delivery delta under TwoSignalDangerGate."
    - "absorbed_swarm_experiments R2-R4: -0.001 in-prompt guidance delta vs +0.268 deterministic host enforcement."
objective: >
  Design the complete modern Symbol Game (PFP) pipeline combining L1-sparse wire codecs, asymmetric P* turn isolation,
  no-answer pre-mining, declarative 11-stage / 20-mode rewriting, 5-seam white/grey-box hooks, and LLM-free mistake mining/solving.
tasks:
  1: "Formalize the L1-sparse communication stack: PfpMss0GrammarConstraint (38-glyph SYM SYS alphabet), mss-boundary-v1 contiguous/disjoint UTF-8 span partition (task, constraint, context, output, unresolved), CompactContextV1 (COMPACT_CHAR_BUDGET = 1300), and PromptShapeShelf."
  2: "Specify the untrusted proposer vs sovereign host boundary: HIDDEN_KEYS stripping + FORBIDDEN_CONTEXT_KEYS refusal in pfp_task_turn.rs, FORBIDDEN_AUTHORITY_FIELD in prompt_artifact.rs, projected wire schema vs unprojected declared_answer_schema, and Stage10Response.authorized_by: None."
  3: "Define the two-pass mistake-mining and L1-sparsification loop: WF3 / pfp_operads::mining (NUMERICAL_GUIDANCE_FORBIDDEN outside Quote.found_in), driver.rs (CemeteryRowV1, EngineTurnStateV1), self_digestion.py whole-corpus replay, and omega_woland_bench::learn (WCold -> ADMISSION_RULE_A_SHA256 -> WWarm -> HostOnly)."
  4: "Integrate the 5 white-box/grey-box seams from WF54 (certificate_first sampling quotient, token-trie logit masking DecodeControlReceipt, C006 scratchpad + AM-4/Treg attractor breaker, TwoSignalDangerGate-gated attention probing, witness-multiplicity-guarded LoRA DPO) as optional bounded instruments under AuthorityEffect: None."
  5: "Port plan for the 3 remaining pure-Python WorkflowFamily classes (WF19, WF41, WF51 in layer7.py) onto the unified Rust host so all 48 classes share one hosted/CLI substrate."
refusal_paths:
  - "Refuse any mechanism that injects mathematical guidance prose as a substitute for host checking (NO_UNVERIFIED_PROSE_GATE)."
  - "Refuse any unprojected float literal in canonical wire digests (FLOAT_IN_EXACT_CHANNEL)."
output_contract:
  derived_under_policy: SPK-001
  required_sections:
    - "summary: {narrowest_defensible_thesis, evidence_scope, next_concrete_test}"
    - "process_integrity: {seed_allows_theory_refutation, detected_prompt_biases, should_continue}"
    - "l1_sparse_wire_and_rewriting_spec"
    - "mistake_mining_and_llm_free_path"
    - "five_seam_and_family_port_plan"
```

### 4.3 Prompt 2 — Exact Colored Operads, Capture, Real-Time Injection & Cross-Domain Reuse

```yaml
policy_id: SPK-001
authority_effect: None
prompt_id: PROMPT_2_EXACT_OPERADS_AND_REUSE
generation_id: 0
depends_on_c0_spine: PROMPT_0_SHARED_SPINE_LOCK
terms:
  holds_on:
    - "omega_engine/crates_rs/omega_operad_canon/src/lib.rs"
    - "omega_engine/crates_rs/omega_operad_theory/src/{lib.rs,foundation/,realization/,deformation/,geometric/,applications/,kernel/}"
    - "omega_engine/crates_rs/omega_operads/src/{lib.rs,workflow_quotient.rs,operad_runtime.rs,skill_garden.rs,immune_guards.rs}"
    - "omega_engine/crates_rs/pfp_operads/src/{lib.rs,term.rs,laws.rs,ledger.rs,mining.rs,loading.rs,families/wf49.rs}"
    - "omega_engine/crates_rs/omega_symbol_game_runtime/src/{operad.rs,operand.rs,catalog/prompt_operads.v1.json}"
    - "omega_engine_pfp/infrastructure/yaml/prompts/templates/{template_operad_categorical.yaml,template_operad_compressed.yaml}"
    - "omega_engine/crates_rs/omega_woland_bench/src/learn/reuse.rs"
  empirical_baselines_retained:
    - "template_operad_compressed.yaml 7/7 stored lexical flags (14.30x input-token ratio) are non-semantic and non-authoritative (pilot_008 accepted empty output)."
    - "omega_woland_bench::learn::reuse performs host-supplied lexical relation_roles transfer across T6 disguises, not autonomous structural transfer [OPEN_RESIDUAL]."
objective: >
  Specify the exact mathematical and operational lifecycle of Colored Operads: formal multicategory definition,
  extraction/capture from solved and failed runs, content-addressed storage, bounded real-time prompt injection,
  and longitudinal cross-domain transfer, while consolidating the 4-crate operad split.
tasks:
  1: "Align the 3 operadic type strata into one exact mapping table: (a) omega_operad_canon 10-colour canon (Audit..State) + DdcOp; (b) omega_operad_theory 5-tier hierarchy (PlanarColoredOperad, SymmetricColoredOperad, MonoidalOperad, OperadAlgebra, QuadraticOperad/BarCobarResolution, LittleDisksConfiguration, OEASWorkflowOperad) + kernel/{canonical,terms,reindex,capability}; (c) prompt-level PromptColour (7 built-ins + catalog extensions) and COPP-v1 / COPP-v2-COMPACT."
  2: "Define the exact capture and anti-contamination pipeline: LeafTextSpan byte-exact slicing -> OperadTree o_i grafting -> CongruenceIdeal / NullTree absorption + AnnihilatorDecoy -> pre-mining NUMERICAL_GUIDANCE_FORBIDDEN check -> content-addressed canonical_id + ReindexedTerm -> SkillOperandV1 (status: Candidate)."
  3: "Specify real-time injection vs longitudinal reuse: (a) real-time select_operands_for_injection (Promoted-only, <=3 operands, <=1600 bytes/operand, <=400 tokens/operand, <=1200 total tokens) + loading::load SHA-256 deterministic seed headers; (b) longitudinal OperationalWorkflowQuotient (A o A = A collapse while preserving A o B != B o A), wf49.rs multi-dialect seal_chain invariance, and explicit boundary between host relation_roles transfer vs unlearned structural transfer."
  4: "Design the consolidation cut across omega_operad_canon, omega_operad_theory, omega_operads, and pfp_operads (including removing pfp_operads/src/families/immune.rs duplicate and respecting D-wo_005-1 adapter boundaries)."
refusal_paths:
  - "Refuse any uncatalogued colour string (UNDECLARED_COLOUR) or unpromoted operand injection (UNPROMOTED_OPERAND_REFUSED)."
  - "Refuse any claim that lexical compression ratios demonstrate semantic correctness (LEXICAL_COMPRESSION_NOT_VERIFICATION)."
output_contract:
  derived_under_policy: SPK-001
  required_sections:
    - "summary: {narrowest_defensible_thesis, evidence_scope, next_concrete_test}"
    - "process_integrity: {seed_allows_theory_refutation, detected_prompt_biases, should_continue}"
    - "exact_operadic_model_and_type_mapping"
    - "capture_storage_realtime_injection_and_reuse"
    - "four_crate_consolidation_plan"
```

### 4.4 Prompt 3 — PCiv Lifecycle & Unified EIS Real-Time/Longitudinal Immunity

```yaml
policy_id: SPK-001
authority_effect: None
prompt_id: PROMPT_3_PCIV_AND_EIS_LIFECYCLE
generation_id: 0
depends_on_c0_spine: PROMPT_0_SHARED_SPINE_LOCK
terms:
  holds_on:
    - "omega_engine/crates_rs/omega_prompt_civilization/src/{record.rs,forge.rs,genealogy.rs,lamarckian.rs,fitness.rs,rank.rs,pharmacy.rs,immune/}"
    - "omega_engine/crates_rs/omega_prompt_workbench/src/{topology.rs,quantum.rs,check.rs,apply.rs}"
    - "omega_engine_prompt_civilization/{domain/,use_cases/}"
    - "omega_engine/crates_rs/omega_epistemic_immune_system/src/{thymus.rs,normalization.rs,danger_gate.rs,allostery.rs,regulation.rs,formulary.rs,anti_skill.rs,pfp_turn_loop.rs}"
    - "omega_engine/crates_rs/pfp_immune/src/"
    - "omega_engine_epistemic_immune_system/{domain/external_admission.py,use_cases/,antibodies/,antiskills/}"
  empirical_baselines_retained:
    - "WF53 offline replay under TwoSignalDangerGate yielded 0 delivery delta without live host Signal 2."
    - "Legacy omega_engine_pfp/domain/bounded_contexts/governance/immune/ triggers DEFENSIVE_LOCKDOWN on Signal 2 alone (divergent defect)."
    - "DetectorRule.affinity_score is already Fraction/BigRational (value_objects.py:310-339, clonal_selection.rs:140-211, omega_prompt_civilization/src/immune/clonal.rs:23-80); remaining debt is dead _exact: bool in clonal_selection.rs:196,267, unread affinity_score tally, and stale oeeis_residual_obligations.md:38-46 [OPEN_RESIDUAL]."
objective: >
  Design the unified Prompt Civilization (PCiv) evolutionary lifecycle and single-owner Epistemic Immune System (EIS)
  covering both real-time turn screening and longitudinal cross-generation selection, taint propagation, and consolidation.
tasks:
  1: "Define PCiv Genome & Canalization: PromptGenomeV1 SHA-256 identity, CustodyTier (Wild -> Candidate -> Reviewed -> Admitted -> Suspended/Revoked + CemeteryHeadstoneV1), ProtectedSpanV1 immutable cores vs plastic scaffolds (PROTECTED_SPAN_MUTATION_REFUSED), and workbench clause-slot GF(2) frustration + 24 SELF_AUTHORITY_KEYS checks."
  2: "Define Longitudinal Selection & Lineage Hygiene: two-graph LineageGraphV1 (causal InheritanceEdgeV1 with omega.lineage.edge.v1 witness and max_depth <= 5 vs non-causal reference_edges / RetrievedPrecedent), LamarckianMutationReceiptV1 (1 <= d <= 10 attenuation (1/2)^d), non-scalarized Pareto PromptFitnessV1 (0 task_success_credit on syntax-only refusals), ExactPageRankSolverV1 (BigRational alpha = 17/20), PopulationPolicyV1 (60/30/10), and Socratic PRIME_00-09 elenchus."
  3: "Define Unified EIS (Real-Time + Longitudinal): ThymusGate (SHA-256 self-panel, MAX_SAFE_PATTERN_CHARS = 256, NormalizedMatcher), strict 4-part TwoSignalDangerGate (Signal 1 AND host IndependentDangerSignal, TWO_SIGNAL_COLLAPSE guard), AllostericConsensusGate (BigRational Hill 1..=16, MAX_EXACT_BITS = 256), TregSupervisor (129-bit BigUint FDP <= 1/10, min_samples = 10), EPIC-OE-PHARMACY-001 (>=2 distinct observation_digests, FIXTURES_IDENTICAL check), and 12 FailureClass detectors."
  4: "Produce the exact migration plan collapsing the 4 immune engines into omega_epistemic_immune_system, removing the dead _exact: bool toggle from clonal_selection::DetectorRule::stimulate, auditing/wiring the unread affinity_score tally, and updating stale oeeis_residual_obligations.md prose."
refusal_paths:
  - "Refuse Signal-2-alone defensive lockdown or model-authored Signal 2 (TWO_SIGNAL_COLLAPSE)."
  - "Refuse automated promotion past CANDIDATE without HumanAdmissionApplierV1."
output_contract:
  derived_under_policy: SPK-001
  required_sections:
    - "summary: {narrowest_defensible_thesis, evidence_scope, next_concrete_test}"
    - "process_integrity: {seed_allows_theory_refutation, detected_prompt_biases, should_continue}"
    - "pciv_lifecycle_and_evolution_spec"
    - "unified_eis_realtime_and_longitudinal_spec"
    - "four_immune_engine_consolidation_and_clonal_cleanup"
```

### 4.5 Prompt 4 — DDC Output Pipeline, $C^0 \to C^k$ Prime Algorithms & LLM-Free Woland Solving

```yaml
policy_id: SPK-001
authority_effect: None
prompt_id: PROMPT_4_DDC_COHOMOLOGY_AND_WOLAND_TASKS
generation_id: 0
depends_on_c0_spine: PROMPT_0_SHARED_SPINE_LOCK
terms:
  holds_on:
    - "omega_engine/crates_rs/omega_wdp/src/ddc/{ddc_alphabet.rs,parser.rs,degree_tower.rs,episode.rs,motif.rs,move_network.rs,ddc_trace.rs,mod.rs}"
    - "omega_engine/crates_rs/omega_wdp/src/prime_algos/{prime_candidate.rs,prime_algorithm_0_admission.rs,prime_algorithm_0.rs,licensed_lift_gate.rs,prime_algorithm_1.rs,prime_algorithm_2.rs,descent_engine.rs}"
    - "omega_engine/crates_rs/omega_wdp/src/coda/"
    - "omega_engine/crates_rs/{omega_homology,omega_holonomy,omega_sheaf_theory,omega_local_green_global_red_lggr,omega_higher_category_theory,omega_solvers,omega_functional,alpha_engine}/src/"
    - "omega_engine/crates_rs/omega_woland/src/{specialization.rs,gluing_wal.rs,stage/ddc_tape_evaluator.rs,research_loop/}"
    - "omega_engine/crates_rs/omega_woland_bench/src/"
  open_residuals_retained:
    - "omega_epk/src/adequacy.rs never returns Adequate [OPEN_RESIDUAL]."
    - "omega_certifiers/src/phi1_certifier.rs is SOURCE_BINDING_ONLY_NOT_NATIVE_LEAN_REPLAY [OPEN_RESIDUAL]."
    - "seat_cover_correspondence G1-G10 and omega_woland/src/scene_plan.rs max_parallel == 1 [OPEN_RESIDUAL]."
objective: >
  Design the complete DDC output pipeline and Woland task execution architecture over the C^0 -> C^1 -> C^2 -> ... -> C^k
  cohomological infrastructure and Prime Algorithms, specifying exact escalation conditions for higher C^k and LLM-free HostOnly solving.
tasks:
  1: "Specify the DDC Output Management Pipeline: DdcOp {E, R, C, I, Lambda, D, M, T}, DdcTrace Hole-7 gated terminalization (import -> OracleNeeded), DdcTapeParser exact BigRational hash-chain parsing (MAX_DECIMAL_EXPONENT = 4096), DDCTapeDFA (LegacyV1, OearsV1, ExperimentalZV1) with rollback archiving, EpisodeSegmenter witness dominance (Phi1 == 0 and Gamma2 > 0 remains OpenObstruction), MoveNetwork FutileCycle detection (len <= 8), and mine_ddc_ngrams (n <= 6)."
  2: "Specify the C^0 -> C^1 -> C^2 -> ... -> C^k Escalation Architecture: BinaryCochainSegment (d_k o d_{k-1} == 0, MAX_SIMPLEX_DEGREE = 62), DetectThenRepairPacket, omega_homology / omega_holonomy (verify_discrete_bianchi_identity) / omega_sheaf_theory / omega_epk LGGR I-VI (rank(Q * D) == rank(D) over BigRational, MAX_LGGR_CELLS = 4096), and omega_higher_category_theory coherence/nerve."
  3: "Bind Prime Triad Execution to Woland Tasks: Prime -1 (CandidateProposalV1) -> Prime 000 (7-step admit -> 12-step run_admitted, step9_licensed_lift_gate NineUpLiftBits) -> Prime 001 (TransportStatus::Proposed + sealed LossLedger) -> Prime 002 (can_continue_n 9 conjuncts + 6 AntiCheatLaws + BoundedStopping + ResidualNonIncrease + non-Clone linear StepPermit/TerminalPermit), integrated with SwarmSpecialization (11 PortNames, 7 ACTS) and WF_RESEARCH_PFP (BudgetLedger, 11 Dispositions)."
  4: "Detail the LLM-Free HostOnly Solving & Learning Loop (omega_solvers, omega_functional, alpha_engine, coda_gtla::evaluate_exact, omega_woland_bench Exam Lane 1 HostOnly) and exact halting conditions when SameCarrierExhaustion holds and carrier lift (DdcOp::Λ) is required."
refusal_paths:
  - "Refuse C^k escalation if d_k o d_{k-1} != 0 (CochainIdentityViolation) or any of the 6 AntiCheatLaws fails (NoDegreeLaundering, NoLiftLaundering, NoAnomalonEvasion, OldSkeletonPreservation, DetectorRevalidation, FirstUnresolvedDegreeHonesty)."
  - "Refuse resolving an episode when Gamma2 > 0 even if Phi1 == 0 (WITNESS_DOMINANCE_VIOLATION)."
output_contract:
  derived_under_policy: SPK-001
  required_sections:
    - "summary: {narrowest_defensible_thesis, evidence_scope, next_concrete_test}"
    - "process_integrity: {seed_allows_theory_refutation, detected_prompt_biases, should_continue}"
    - "ddc_output_and_tape_pipeline"
    - "cochain_escalation_and_prime_triad_binding"
    - "llm_free_hostonly_solving_and_woland_tasks"
```

### 4.6 Prompt 5 — Cross-Pillar Seam Gluing & Falsification Integration Review (`C^1` LGGR Check)

```yaml
policy_id: SPK-001
authority_effect: None
prompt_id: PROMPT_5_CROSS_PILLAR_SEAM_GLUING
generation_id: 0
depends_on:
  - PROMPT_0_SHARED_SPINE_LOCK
  - PROMPT_1_MODERN_SYMBOL_GAME_PFP
  - PROMPT_2_EXACT_OPERADS_AND_REUSE
  - PROMPT_3_PCIV_AND_EIS_LIFECYCLE
  - PROMPT_4_DDC_COHOMOLOGY_AND_WOLAND_TASKS
terms:
  holds_on:
    - "omega_engine/crates_rs/omega_woland/src/gluing_wal.rs (WalGluingLedger, check_presheaf_gluing, check_report_query_factorization)"
    - "omega_engine/crates_rs/omega_local_green_global_red_lggr/ (LGGR I-VI)"
    - "omega_engine/crates_rs/omega_context_verify/src/lib.rs (Mode::{Historical,Evidence,CrossVersion})"
    - "omega_engine/crates_rs/omega_sandbox/src/{windows.rs,posix.rs}"
    - "omega_engine_woland/use_cases/base_swarm/woland_swarm.py (WolandSpineV1)"
objective: >
  Act as the C^1 Čech coboundary and adversarial falsification reviewer across the outputs of Prompts 0-4.
  Hunt Local-Green / Global-Red (LGGR) seam contradictions, unowned interfaces, float leaks, and firewall bypasses across Loop A and Loop B.
tasks:
  1: "Run WalGluingLedger-style constant compatibility checks across Prompts 0-4: verify canonical JSON encodings (2 only), closed PromptColour / OperadColour / DdcOp / FailureClass enums, byte/token budgets (1300 chars, 1600 B, 400/1200 tok, 256-char pattern, 4096 exp, 62 simplex), and PortName licensing match without drift."
  2: "Trace 4 hostile cross-pillar counterexamples end-to-end: (a) Model-authored Signal 2 + lexical compression 14.30x empty reply (must hit TWO_SIGNAL_COLLAPSE / MALFORMED, never ACCEPTED); (b) Unpromoted Candidate SkillOperandV1 injected into WWarm (must trigger UNPROMOTED_OPERAND_REFUSED); (c) Phi1 == 0 with Gamma2 > 0 episode + DDC tape missing T terminal (must remain OpenObstruction / OracleNeeded); (d) Cross-pillar mutation attempting automated PROMOTED or ACCEPT via Stage10 or research_loop (must be blocked by Human Promotion Firewall)."
  3: "Verify physical isolation and rebuild safety: confirm reqwest remains confined to omega_woland::providers::transport, omega_context_verify remains zero-reqwest empty-env, omega_sandbox::posix stays fail-closed, and omega_contracts/build.rs gains zero prompt/gate asset dependencies."
  4: "Emit a typed GluingVerdict (Compatible vs Obstruction with exact seam locus U_i cap U_j) and concrete Cargo/pytest regression commands to falsify each seam."
refusal_paths:
  - "If any two pillars disagree on a shared type, budget, or refusal code, emit LGGR_SEAM_OBSTRUCTION naming both pillars and the conflicting fields."
  - "Never average or smooth conflicting pillar definitions; surface every obstruction explicitly."
output_contract:
  derived_under_policy: SPK-001
  required_sections:
    - "summary: {narrowest_defensible_thesis, evidence_scope, next_concrete_test}"
    - "process_integrity: {seed_allows_theory_refutation, detected_prompt_biases, should_continue}"
    - "seam_gluing_compatibility_matrix"
    - "hostile_cross_pillar_counterexamples"
    - "gluing_verdict_and_falsification_commands"
```

---

## 5. Source & Contract Grounding Table

| Design Component / Symbol | Baseline Tag | Directly Inspected Path & Verified Symbol(s) |
|---|---|---|
| **Unified Daemon & Runtime Surface** | `[ANOMALON_1ccfd859cc]` | `omega_engine/crates_rs/omega_symbol_game/src/invoke.rs` (`RUNTIME_ACTIONS`, `RuntimeRequestV1`, `RuntimeOutcomeV1`/`V2`, `RuntimeRefusalV1`, `InputBinding`), `daemon.rs` (`run_daemon_loop`, `handle_daemon_request`), `mcp.rs` (`tool_catalog`, `tool_set_digest`, `unsupported_protocol`), `server.rs` (`App::guarded_call`, `guarded_work_call`), `woland_host.rs` (`RuntimeTransitions`, `ObservedSeatTransport`), `challenge.rs` (`hidden_case_manifest_sha256`) |
| **Parametric Swarm Kernel, Transport & Research Loop** | `[ANOMALON_1ccfd859cc]` | `omega_engine/crates_rs/omega_woland/src/specialization.rs` (`SwarmSpecialization`, `PortName` 11 variants, `ACTS`), `providers/transport.rs` (`VerifiedHttpClient`, `HttpClient`, `OversizeReceipt`), `research_loop/{mod.rs,budget.rs,routing.rs,phase.rs,invalidation.rs}` (`BudgetLedger`, `Disposition` 11 variants, `RoutingTerminal`), `gluing_wal.rs` (`WalGluingLedger`, `check_presheaf_gluing`, `check_report_query_factorization`), `stage/ddc_tape_evaluator.rs` (`DDCTapeDFA`, `DdcDialect`, `StepReceipt`) |
| **OS Sandbox & Isolated Replay** | `[ANOMALON_1ccfd859cc]` | `omega_engine/crates_rs/omega_sandbox/src/{windows.rs,posix.rs}` (Windows Restricted Token / Job Object / `PROC_THREAD_ATTRIBUTE_HANDLE_LIST`; POSIX fail-closed `IsolationUnavailable`), `omega_context_verify/src/lib.rs` (`Mode::{Historical,Evidence,CrossVersion}`, `run_replay`, `Ed25519RecordKey`, `ParentDir` rejection), `omega_replay/src/lib.rs` (`T3Verifier`, `RunFolder`, `witness_from_t3_replay`) |
| **PFP Turn Gate, Operads & Schemas** | `[ANOMALON_1ccfd859cc]` | `omega_engine/crates_rs/omega_symbol_game_runtime/src/{pfp_task_turn.rs,prompt_artifact.rs,operad.rs,operand.rs,driver.rs,lean_verify.rs}`, `omega_engine/crates_rs/pfp_operads/src/{mining.rs,grounding.rs,loading.rs,families/wf49.rs}`, `omega_engine/crates_rs/{omega_operad_canon,omega_operad_theory,omega_operads}/src/`, `omega_engine_pfp/infrastructure/yaml/{pfp_data_types.yaml,stages/controller.yaml,modes/modes_manifest.yaml,rewriting/rewriting_types.yaml,prompts/templates/template_operad_categorical.yaml,prompts/templates/template_operad_compressed.yaml}` |
| **PCiv & EIS** | `[ANOMALON_1ccfd859cc]` | `omega_engine/crates_rs/omega_prompt_civilization/src/{record.rs,forge.rs,genealogy.rs,lamarckian.rs,fitness.rs,rank.rs,pharmacy.rs,immune/}`, `omega_prompt_workbench/src/`, `omega_epistemic_immune_system/src/{thymus.rs,danger_gate.rs,allostery.rs,regulation.rs,formulary.rs}`, `pfp_immune/src/`, `omega_engine_epistemic_immune_system/` |
| **DDC, Prime Algorithms & Cohomology** | `[ANOMALON_1ccfd859cc]` | `omega_engine/crates_rs/omega_wdp/src/{ddc/,prime_algos/,coda/}`, `omega_engine/crates_rs/{omega_homology,omega_holonomy,omega_sheaf_theory,omega_local_green_global_red_lggr,omega_higher_category_theory,omega_solvers,omega_functional,alpha_engine}/src/`, `omega_woland_bench/src/{disguise.rs,arms.rs,learn/}` |
| **Python Thin Orchestration & Self-Digestion** | `[ANOMALON_1ccfd859cc]` | `omega_engine_woland/use_cases/base_swarm/woland_swarm.py` (`OmegaEngineWolandSwarm`, `WolandSpineV1`, `SwarmBoutResultV1`), `omega_engine_woland/use_cases/self_digestion.py` (`ObservationFact`, `Detector`, `Outcome`, `validate`, `catalogue_entry`), `omega_engine_pfp/domain/bounded_contexts/symbol_game/stages/stages.py` (`HOST_STAGES`, `SEAT_BY_STAGE`, `Stage10Response`) |
| **Review Blueprint & Empirical Controls** | `[CODEX_WOLAND_REVIEW]` / `[CODEX_PFP_d8260ceb]` | [../00_INDEX.md](../00_INDEX.md), [../90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md](../90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md), [../05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md](../05_RUST_CRATES_WOLAND_AND_SYMBOL_GAME.md), [../06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md](../06_RUST_CRATES_MATH_OPERADS_IMMUNE_PCIV.md), [../07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md](../07_PFP_CODEX_STRATEGIES_WORKFLOWS_EIS_PCIV.md), [../08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md](../08_ANOMALON_PFP_AND_CROSS_REPO_EVOLUTION.md) |

---

## 6. Open Residuals & Falsifiable Next Gates

### 6.1 Open Residuals (`[OPEN_RESIDUAL]`)

1. **Quadruple Immune Split & Clonal Exactness Cleanup Debt:** `omega_epistemic_immune_system`, `pfp_immune`, `pfp_operads/src/families/immune.rs`, `omega_prompt_civilization/src/immune/`, and legacy `omega_engine_pfp/.../immune/` (Signal-2-alone `DEFENSIVE_LOCKDOWN`) coexist. While `DetectorRule.affinity_score` and `affinity_boost` are already migrated to exact `Fraction`/`BigRational` (`value_objects.py:310-339`, `clonal_selection.rs:140-211, 410-513`, `omega_prompt_civilization/src/immune/clonal.rs:23-80`), the dead `_exact: bool` parameter (`clonal_selection.rs:196, 267`), the unread `affinity_score` tally, and stale `f64` debt prose in `oeeis_residual_obligations.md:38-46` remain open.
2. **4 Canonical JSON Encodings & Dual Dispatchers:** `omega-sorted-json-no-float-v1`, `omega-canonical-v1`, RFC 8785 `JCS`, and Python `sorted_ascii_json` plus `woland_support` multiplexed dispatch and generic `mcp.rs` schemas remain active until Cuts 1–2 land.
3. **3 Research Stacks, 36 Duplicate YAMLs & 12 `type_register/` Collisions:** OEARS, `WF_RESEARCH_PFP`, and `research_swarm` remain separate; 36 gate YAMLs are duplicated across `omega_engine_woland` and `omega_engine_pfp`; `WF19`, `WF41`, `WF51` remain pure Python.
4. **Formal & Runtime Verification Ceilings (`G1`–`G10`):** `omega_epk/src/adequacy.rs` never returns `Adequate`; `omega_certifiers/src/phi1_certifier.rs` is `SOURCE_BINDING_ONLY_NOT_NATIVE_LEAN_REPLAY`; `omega_sandbox/src/posix.rs` fails closed (`IsolationUnavailable`); `omega_woland/src/scene_plan.rs` forces `max_parallel == 1`; `omega_woland_bench::learn::reuse` relies on host-supplied lexical `relation_roles` rather than learned structural transfer; `WF52` retains `NATIVE_BINARY_CHANGED` custody drift.
5. **Non-Hermetic Python Defaults:** `DualWitnessCertificate.receipt_hash()` `blake3 -> sha256` fallback, `CandidateEvaluationGateV1(require_parent_verification=False)`, and `runtime.py:1242` import-time `wire_research_protocols()` remain open until Cut 3 lands.

### 6.2 Falsifiable Next Gates

| Gate ID | Target Verification | Concrete Check / Falsification Criterion |
|---|---|---|
| **G-RECOMP-01** | Reconciled `[ANOMALON_1ccfd859cc]` Core Suite | Run `cargo test --offline -p omega_contracts -p omega_policy -p omega_sandbox -p omega_context_verify -p omega_symbol_game_runtime -p omega_symbol_game -p omega_woland -p omega_epistemic_immune_system -p omega_prompt_civilization -p omega_wdp -p pfp_operads`; must pass with zero network calls (`omega_context_verify` empty-env replay passes). |
| **G-RECOMP-02** | Prompt 0 $C^0$ Contract Lock | Verify the frozen $C^0$ contract table resolves the 4 JSON encodings -> 2, leaves `omega_contracts/build.rs` untouched by prompt/gate YAML assets, and generates non-generic per-action `--mcp` schemas. |
| **G-RECOMP-03** | Immune & Operand Firewall Parity | Inject (a) Signal 2 `HIGH` alone (must yield `HoldUncorroborated` / `DIAGNOSTIC_ONLY`, never `DEFENSIVE_LOCKDOWN`), (b) model-authored Signal 2 (must emit `TWO_SIGNAL_COLLAPSE`), and (c) `OperandStatus::Candidate` into `select_operands_for_injection` (must return `[]`, never injected). |
| **G-RECOMP-04** | Loop A & Loop B End-to-End Seam Audit (Prompt 5) | Execute `WalGluingLedger::check_presheaf_gluing` across Prompts 1–4 outputs (`Status::Compatible`), confirm `Gamma2 > 0` never transitions to `Resolved` (`EpisodeSegmenter`), confirm `self_digestion.py` rejects any rule with 1 counterexample, and confirm `Stage10Response.authorized_by` remains `None`. |
