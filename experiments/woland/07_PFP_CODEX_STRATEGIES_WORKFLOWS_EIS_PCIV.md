# PFP in Codex (`experiments/pfp/`): LLM Communication Strategies, Workflows `WF1`–`WF57`, Epistemic Immune System, Prompt Families & Societies

**AuthorityEffect:** None.  
**Target Subsystem:** `experiments/pfp/` (Proposal Fidelity Protocol deposit inside `omega_codex`)  
**Source Commit Baseline:** `proposal_fidelity_protocol_pfp` @ `d8260ceb4013fd299fda11d4f4e5e809a658fde1` (`35,812` imported files + `133` pre-existing `omega_codex`-only files + `11` root/metadata deltas = `35,956` total files on disk, with `13` colliding prior blobs preserved in [prior_omega_reconstruction/README.md](../pfp/prior_omega_reconstruction/README.md))  
**Scope Note:** This review covers the deposited `experiments/pfp/` tree only. It does not claim runtime equivalence with `anomalon` (`ea049b0a` / `ac437050`) or `experiments/woland/_archive/` (`V0.0RC`).

---

## 1. Executive Summary & Claim Hygiene

`experiments/pfp/` houses the Proposal Fidelity Protocol (`PFP`) estate: a multi-language research, verification, and agent-elicitation workbench combining:

1. **Structured LLM Elicitation & Communication Protocols** across `57` numbered workflows (`WF1`–`WF57`), a 5-seam white-box/grey-box intervention stack ([llm_mechanisms.py](../pfp/pfp_core/llm_mechanisms.py)), `P*` / `P_research` staged packet formats ([owe_200.md](../pfp/pfp_data/owe_200.md), [seed_01_fugu_ultra.md](../pfp/pfp_data/seed_01_fugu_ultra.md)), and the 22-operator 7-act adversarial dialogue engine ([ops/adversary/](../pfp/ops/adversary/use_cases/act_helpers.py)).
2. **An Epistemic Immune System (`EIS`)** implemented across three distinct code layers—[eis/](../pfp/eis/README.md), [pfp_core/immunity.py](../pfp/pfp_core/immunity.py) / [caller_feedback.py](../pfp/pfp_core/caller_feedback.py), and [pfp/domain/immune/](../pfp/pfp/domain/immune/turn_loop_wiring.py)—backed by Rust pharmacy/immune crates and [SCORING.md](../pfp/SCORING.md) v2.0.0.
3. **A Prompt Civilization & Inheritance Layer (`PCIV`)** ([pciv/](../pfp/pciv/documentation/README.md), [pfp_core/civilization.py](../pfp/pfp_core/civilization.py)), `v0.0` placeholder directories for [actors/](../pfp/actors/README.md) and [institutions/](../pfp/institutions/README.md), and dual-era [operads/](../pfp/operads/README.md) (both a `v0.0` `C_10` 3-language kernel and a multi-hundred-skill `.agents`/MCP capability registry).
4. **A Migrating Rust Execution Substrate** ([code/rust/Cargo.toml](../pfp/code/rust/Cargo.toml), `pfp_operads`, `pfp_immune`, `pfp_cli`, `RustSymbolGameHost`) paired with Lean 4 mechanization ([lean4/README.md](../pfp/lean4/README.md)) and `4,803` files under [atlas/archive/pfp/](../pfp/atlas/archive/pfp/005_pfp_practitioners_field_manual/README.md).

**Claim-Hygiene Summary:**
- **What the inspected artifacts support:** Offline deterministic fixture suites verify contract schemas, Rust-hosted operad/scoring rules for `WF1`–`WF5`, `36` `HostedFamily` workflows, and `3` CLI-backed `WorkflowFamily` workflows (`WF55`–`WF57`), exact rational Pareto/PageRank/taint algebra in Python and Rust, and `24` recorded live finite-QM benchmark runs in `WF52` (best observed score `88/100`, all `24` runs retaining mathematical errors).
- **What the inspected artifacts do not support:** Neither general truthfulness of arbitrary LLM outputs nor broad live delivery improvements from offline `EIS`/`PCIV` filtering. In `WF53`, the benchmark README explicitly records that offline `pfp_eis_pciv_regulated` matched `direct_with_public_checks` (`0` delivery delta) because `TwoSignalDangerGate.decide()` holds only when both AST pattern matching (`Signal 1`) and host-supplied danger (`Signal 2`) fire. Furthermore, `actors/` and `institutions/` are `v0.0` specification placeholders with zero runtime code.
- **Narrowest defensible claim:** `experiments/pfp/` provides concrete, replayable packet schemas, prompt-redaction transforms, exact rational evaluators, and bounded refusal/quarantine mechanisms that constrain how model proposals enter host-checked workflows under declared `Terms` (`AuthorityEffect: None`).
- **Next check needed:** Execute a full cross-boundary parity run between `experiments/pfp/code/rust` and `anomalon` crates (`D-wo_005-1` resolution) and port the remaining `9` pure-Python `WorkflowFamily` definitions (`WF15`, `WF19`, `WF22`, `WF28`, `WF34`, `WF37`, `WF41`, `WF49`, `WF51`) to `pfp_operads` (in `anomalon` `[MAIN_ea049b0a]`, `6` of these were later ported to reach `42` `HostedFamily` + `3` pure-Python + `3` CLI-backed = `48` total).

---

## 2. Architectural & Dependency Map

At deposit time (`d8260ceb`), `experiments/pfp/` fuses six reconstruction pillars documented in [README.md](../pfp/README.md), [IMPORT.md](../pfp/IMPORT.md), and [plans/00_master_pfp_migration_plan.md](../pfp/plans/00_master_pfp_migration_plan.md) with legacy `omega_codex` modules (`ops/`, `prior_omega_reconstruction/`):

```text
                       +---------------------------------------------------+
                       |  Contracts, Terms & Schemas                       |
                       |  contracts/schema/*.json, SCORING.md (v2.0.0),    |
                       |  governance/policy.json, pfp_data/*.md            |
                       +-------------------------+-------------------------+
                                                 |
         +---------------------------------------+---------------------------------------+
         |                                       |                                       |
         v                                       v                                       v
+--------------------+              +-------------------------+              +------------------------+
| Standalone & Core  |              | Epistemic Immune System |              | Prompt Civilization    |
| Workflows          |              | (Three Code Surfaces)   |              | & Operads              |
| - pfp/workflows/   | <----------> | - eis/ (clean arch)     | <----------> | - pciv/ (lineage DAG,  |
|   wf0001..wf0005   |  screen_     | - pfp_core/immunity.py  |  antibody    |   PageRank, Pareto,    |
| - pfp_core/        |  caller_turn |   & caller_feedback.py  |  inheritance |   taint, 60/30/10)     |
|   workflow_families|  & Binding   | - pfp/domain/immune/    |  & cure      | - operads/ (C_10 +     |
| - workflows/       |              |   (7-point turn loop)   |              |   skill catalog)       |
|   wf01..wf57, dag/ |              +------------+------------+              +-----------+------------+
+---------+----------+                           |                                       |
          |                                      v                                       v
          |                         +----------------------------------------------------+
          |                         | Sovereign Rust & Formal Substrates                 |
          +-----------------------> | - code/rust/pfp_operads & pfp_cli (600KB binary)   |
                                    | - code/rust/pfp_immune & core_epistemic_immune_sys |
                                    | - code/rust/core_prompt_civilization & pfp_runtime |
                                    | - lean4/ (20 files: AxiomCensus, SLevel, TowerZeta) |
                                    +----------------------------------------------------+
                                                 ^
                                                 |
                      +--------------------------+--------------------------+
                      | Legacy Monorepo Bridge (ops/) & Pre-Deposit Shell   |
                      | - ops/adversary/ (22 operators, 7 acts, Forge)      |
                      | - ops/engine/crates_rs/, ops/governance/,           |
                      |   ops/operations/, ops/research_papers/             |
                      | - actors/, institutions/ (v0.0 README placeholders) |
                      +-----------------------------------------------------+
```

### Package & Host Boundary Mapping
As configured in [pyproject.toml](../pfp/pyproject.toml) and [conftest.py](../pfp/conftest.py):
- **Python Packages:** `pfp`, `pfp_core`, `pfp_lab`, `eis`, `pciv`, `operads`, `workflows`, `adversary` (mapped to `ops/adversary`), `operations` (mapped to `ops/operations`), `governance.domain` (mapped to `ops/governance/domain`), and `tests`.
- **Host / FFI Boundaries:**
  - `pfp_operad` (built from `code/rust/pfp_operads`): executes `judge`, `envelope`, `mining`, `grounding`, `typing`, `reuse`, and `36` `HostedFamily` workflow checks (`WF6`–`WF14`, `WF16`–`WF18`, `WF20`–`WF21`, `WF23`–`WF27`, `WF29`–`WF33`, `WF35`–`WF36`, `WF38`–`WF40`, `WF42`–`WF48`), plus `3` CLI-backed `WorkflowFamily` workflows (`WF55` in `learning.py`, `WF56` in `candidates.py`, `WF57` in `repair.py`) calling `pfp_operad` subcommands (`witness`, `trial`, `ledger`, `run`, `repair`).
  - `pfp_cli` ([code/rust/pfp_cli/README.md](../pfp/code/rust/pfp_cli/README.md)): standalone `~600 KB` binary exposing `check` (13 static detectors), `seal`, `replay` (path-traversal-fenced), `explain`, `demo`, `skills`, `licence`, and `export --mcp`.
  - `RustSymbolGameHost` / `CORE_SYMBOL_GAME_HOST` ([conftest.py](../pfp/conftest.py)): compiled CDylib bridge (`core_symbol_game_py` / `pfp_immune`) used by `pciv` (`ExactRowReductionSolverV1`, `FixedPointLineageTaintEngineV1`) and `eis` (`PharmacySeeder`). In tests without a compiled wheel, `_host_absence_reason()` skips or reports host absence explicitly rather than mocking.

---

## 3. Unusual LLM Communication & Elicitation Strategies

A central objective of `PFP` is preventing LLMs from fabricating verification, collapsing distinctions under persona/narrative pressure, or reciting preloaded verdicts. Across `pfp/`, `pfp_core/`, `workflows/`, `pfp_data/`, and `ops/adversary/`, this is implemented through concrete, mechanical prompt-engineering and protocol-level interventions rather than free-form chat instructions.

### 3.1 Staged `P*` / `P_research` Packets, Information Asymmetry & Blinding
Rather than passing full repo state or grading code to the generator model, PFP isolates each turn into an **information-asymmetric packet**:
- **Schema & Key Stripping (`PreparePfpTaskTurnUseCase`):** In [pfp/use_cases/pfp_prompt.py](../pfp/pfp/use_cases/pfp_prompt.py), the prompt assembler constructs a strict four-field task-turn envelope (`system`, `user`, `response_schema`, `input_digest`) and strips `HIDDEN_KEYS` (`expected`, `answer`, `solution`, `verifier`, `oracle`, `truth`, `gold`, `reference`, `expected_output`, `hidden`) recursively before serialization. Only the SHA-256 digest of public task inputs crosses into model-visible context; `task_contract` is redacted so grading logic never leaks into the proposal prompt.
- **No-Answer Mining Pre-Pass (`WF3`, `MiningContract`):** In [pfp/workflows/wf0003/workflow.py](../pfp/pfp/workflows/wf0003/workflow.py), a miner model receives the seed prompt under an explicit *anti-answer constraint*: free-text fields in `mining_answer.schema.json` must contain **zero decimal digits** (except operad `arity` and literal `seed_prompt` quote substrings), and may return only up to two structural operations, `focus_slots`, and `failure_triggers`. A separate solver pass (`WF3` solver) then receives only `pfp_mined_attachment` alongside the task under the full slot schema.
- **`P*` / `SPK-001` Research Packets (`pfp_data/`):** Files such as [owe_200.md](../pfp/pfp_data/owe_200.md) (`SPK-001` system/user split) and [seed_01_fugu_ultra.md](../pfp/pfp_data/seed_01_fugu_ultra.md) enforce an explicit separation between **Public Input**, **Forbidden Leakage / Refusal Conditions**, **Target Output JSON Schema**, and **Post-Hoc Grading Oracle**.

### 3.2 Typed Answers, Full-Slot Obligations & Typed Refusals (`WF1`, `WF2`, `WF7`, `pfp_data/`)
Models in PFP are never permitted to return unformatted prose answers or omit uncertain fields:
- **Full-Slot Accounting (`WF2`):** [pfp/workflows/wf0002/workflow.py](../pfp/pfp/workflows/wf0002/workflow.py) requires addressing every slot in `slot_catalogue.json` (minimum core: `carrier`, `equality_policy`, `operands`, `colours`, `operators`, `terminal`, plus `concrete_spans`, `parameter_bindings`, `instantiated_arguments`, `preservation_obligations` for `integer_sum_v1`). Every slot must take disposition `provided` (with nonempty value) or `not_applicable` / `unresolved` (with an **empty value** and a **nonempty reason**), eliminating silent omissions.
- **DDC Trace & Operad Candidate Extraction:** `WF2` forces the model to emit proposed operations (`arity == len(source_colours)` and literal `source_quote` substring present in `seed_prompt` or compact sorted `input_json`) and proposed DDC moves over the 8-letter alphabet (`E` exact repair, `R` residual projection, `C` context exposure, `I` integration, `Λ` structural lift, `D` descent, `M` mutation/typed refusal, `T` terminalization), tagged explicitly as unverified trace proposals rather than execution receipts.
- **Strict JSON Epistemic Grading (`pfp_data/`):** In [seed_01_fugu_ultra.md](../pfp/pfp_data/seed_01_fugu_ultra.md) and [chalmers_stalk_miner_minimax.md](../pfp/pfp_data/chalmers_stalk_miner_minimax.md), models must output `self_grade` (`F0`–`F3`), `operators_used`, `intermediate_bindings`, `congruence_checks`, and `antibody_injections` (explicit annihilators neutralizing flawed reasoning moves). In [pfp_proposal.py](../pfp/pfp/use_cases/pfp_proposal.py), `CheckPfpTaskTurnUseCase` enforces deterministic `REPAIR_RULES` and returns typed refusal codes rather than coercing malformed replies.
- **Typed Refusal Isolation (`WF7` / `WF15` / `pfp_cli`):** Prompts missing a refusal exit trigger `NO_REFUSAL_PATH` (`pfp_cli`), while typed refusals carry bounded error classes so downstream gates distinguish "refused due to missing premise" from "hallucinated pass."

### 3.3 Commit-Reveal, Hostile Mutation & Non-Recitation (`WF29`, `WF30`, `WF48`, `WF51`)
- **Commit-Reveal Isolation (`WF29`, `WF48`):** In [pfp_core/workflow_families/layer4.py](../pfp/pfp_core/workflow_families/layer4.py) (`WF29`, `CheckerSynthesisMutationKill`) and [layer5.py](../pfp/pfp_core/workflow_families/layer5.py) (`WF48`, `CommitRevealMutationGate`), the proposer commits an artifact/checker before reveal and requires mutation kill thresholds (two checkers in `WF48`; valid-case pass + kill rate in `WF29`). Any post-reveal mismatch blocks certification.
- **Constraint-Forcing Anti-Recitation (`WF30`):** [layer1.py](../pfp/pfp_core/workflow_families/layer1.py) (`ConstraintForcingAntiRecitation`) tests a constrained sorting network where memorized textbook networks violate the added parameter constraints.
- **Cheapest Falsifier Exclusions (`WF51`, [exclusions.py](../pfp/pfp_core/exclusions.py)):** In [layer7.py](../pfp/pfp_core/workflow_families/layer7.py) (`ExclusionHypothesisRetest`), `ExclusionHypothesisV1` and `plan_retests()` treat "do not search here" exclusions as hypotheses and direct falsifier spend where models disagree (`cost` vs `evidence_reduction`).

### 3.4 Dialectical Surprise, Gauge Breaks, Nocebo-to-Placebo & 7-Act Retinue (`WF06`, `WF27`, `ops/adversary/`)
The `ops/adversary/` subsystem implements Woland's retinue as an **algebraic differential dialogue loop** rather than purely decorative personas:
- **22 Character Operators ([character_operators.py](../pfp/ops/adversary/domain/residual_algebra/character_operators.py)):** Roles are formalized as typed algebraic operators acting on the residual/defect vector $(\Phi_0, \Phi_1, \dots)$: e.g., `nocebo` / `defect_hunter` (`Azazello`) induces controlled stress/nocebo perturbations to expose hidden defects; `placebo` / `primal_dual` (`Behemoth` / `Koroviev`) constructs dual/placebo stabilizing pairs; `surprise` / `gauge_breaker` (`Woland`) applies non-trivial symmetry/gauge breaks when stagnation occurs (`STAGNATION_SBE_THRESHOLD = Fraction(1, 20)`).
- **7-Act Adversarial Loop ([act_helpers.py](../pfp/ops/adversary/use_cases/act_helpers.py)):** Drives candidate proposals through `execute_act1`..`execute_act5` and beyond: hypothesis generation, hostile counterexample probing, Act III epistemic sieve (`execute_act3_epistemic_sieve` checking `LearningEvidencePreimageV1`), dialectical surprise / 9-dot bridge lift, and primal-dual sealing.
- **Prompt Geometry & Density Control ([prompt_geometry.py](../pfp/ops/adversary/infrastructure/prompt_geometry.py)):** Measures structural constraint density across the Forge geometry adapter so prompts neither collapse into unconstrained prose nor saturate context with redundant clauses.
- **Failure-Derived Rule Transfer (`WF19`) & Structural Rewriting (`WF21`, [wf0005/rewrite.py](../pfp/pfp/workflows/wf0005/rewrite.py), [experiments/p1_rewrite_ab/](../pfp/experiments/p1_rewrite_ab/README.md)):** `wf0005/rewrite.py` parses and renders the closed `"Calculate the exact sum of ..."` integer-sum grammar under `MAX_WIRE_BYTES = 65536` and `packet.ebnf` custody (`source_query()` / `render_source()`), rejecting unparsed suffixes; `WF21` ([layer4.py](../pfp/pfp_core/workflow_families/layer4.py)) permits rewrites only outside protected fences; `p1_rewrite_ab` tests A/B structural prompt rewrites under invariant preservation.

### 3.5 Multi-Agent Topologies, Bounded Compression & Five-Seam White-Box Interventions
- **LGGR 5-Agent Gluing (`WF4`, [wf0004/workflow.py](../pfp/pfp/workflows/wf0004/workflow.py)):** Implements Local-Green-Global-Red (`LggrGluingAdapter`) across 5 agents: individual local shards may pass (`Local Green`) while the glued boundary fails (`Global Red`), detecting cross-shard inconsistencies that single-agent reviewers miss.
- **Multi-Round Antibody Dialogue (`WF26`), 8-Role Audit (`WF28`), Tribunal (`WF15`), Tournaments (`WF31`):** Structured multi-turn protocols where adversarial and auditing seats vote independently under held-out cross-validation (`WF31`) or split into `8` orthogonal audit roles (`WF28`) so agreement requires independent witness evidence.
- **Pinned-Token Scratchpad (`WF24`) & Future-Faithful Compression (`WF34`, [outer_loop_v1rc.py](../pfp/pfp_core/outer_loop_v1rc.py)):** `OuterLoopCompressionControllerV1` maintains pinned constraint tokens across multi-turn rollouts while compacting stale intermediate traces into bounded-size state without dropping active obligations.
- **Diagnostic Trace Selection (`WF38`) & Tiered Funnel ([funnel_v1rc.py](../pfp/pfp_core/funnel_v1rc.py)):** Filters candidate traces through `Tier1..Tier3` verification before invoking costly LLM judges or full suites.
- **Five-Seam Intervention Engine (`WF54`, [llm_mechanisms.py](../pfp/pfp_core/llm_mechanisms.py), [wf54 README](../pfp/workflows/wf54_five_seam_mechanism_showcase/README.md)):** Demonstrates five distinct points where deterministic host machinery intervenes directly in LLM inference/training rather than relying on polite prompting:
  1. **Seam 1 (Sampling Quotient):** Quotienting over candidate decode distributions rather than greedy 1-best generation.
  2. **Seam 2 (Logit / Trie Masking vs Layer-3 Oracle):** Hard-constraining output tokens to grammar/type-valid tries checked against an exact Layer-3 oracle.
  3. **Seam 3 (C006 Scratchpad + AM-4 Attractor + Treg Breaker):** Monitoring scratchpad dynamics for attractor collapse (`AM-4`) and breaking false-alarm feedback loops via Treg suppression.
  4. **Seam 4 (Eager Attention/Steering + `TWO_SIGNAL_COLLAPSE`):** White-box activation/attention probing on Llama/Qwen/Gemma 4 models combined with two-signal host confirmation (`TWO_SIGNAL_COLLAPSE`).
  5. **Seam 5 (Receipt-to-LoRA DPO with Witness Multiplicity Guard):** Converting verified execution receipts into DPO preference pairs while rejecting duplicate/repackaged witnesses (`witness multiplicity guard`) so training data cannot be gamed by echoing one receipt.

### 3.6 Benchmark Realities (`WF50`, `WF52`, `WF53`, `WF54`, `WF57`)
- **`WF50` ([wf50_repo_hygiene/README.md](../pfp/workflows/wf50_repo_hygiene/README.md)):** Staged model-tier pipeline (`Sonnet` survey -> `Opus` review -> `Fable` execution) for repository hygiene.
- **`WF52` ([wf52_finite_qm_benchmark/README.md](../pfp/workflows/wf52_finite_qm_benchmark/README.md)):** Evaluates finite-QM derivation tasks over `24` live recorded runs (total settled spend `USD 0.055614`); the highest observed run (`88/100`, DeepSeek self-critique) still contained mathematical errors—illustrating why PFP treats LLM outputs strictly as unverified proposals. Note: carries a pre-existing `NATIVE_BINARY_CHANGED` custody path drift (`dag\benchmark\...`) from `2ee3083e2`.
- **`WF53` ([wf53_industry_replacement_benchmark/README.md](../pfp/workflows/wf53_industry_replacement_benchmark/README.md)):** Evaluates `6` operational arms across `4` coding/repair tasks under audit-hook jails, Docker containers, and Vercel micro-VMs. Records an explicit negative control: offline context reduction cut estimated tokens `4`–`11x`, whereas `pfp_eis_pciv_regulated` yielded **zero delivery delta** over `direct_with_public_checks` in offline replay because `TwoSignalDangerGate.decide()` holds when host danger (`Signal 2`) is absent.
- **`WF57` ([repair.py](../pfp/pfp_core/workflow_families/repair.py)):** Host-tested patch repair where candidate patches must survive host test execution and regression boundaries before seal.

---

## 4. Epistemic Immune System (`EIS`)

The Epistemic Immune System (`EIS`) prevents malformed rules, self-certifying prompts, and deceptive claims from entering or persisting in the agent loop. Noticeably, `experiments/pfp/` contains **three overlapping immune implementations** alongside [SCORING.md](../pfp/SCORING.md) v2.0.0.

### 4.1 Clean-Architecture `eis/` Subsystem & Core Biological Gates
Documented in [eis/README.md](../pfp/eis/README.md), [eis/](../pfp/eis/) implements Matzinger-inspired two-signal and immunological tolerance primitives:
- **Two-Signal Danger Gate ([danger_gate.py](../pfp/eis/domain/danger_gate.py), [danger_signals.py](../pfp/eis/domain/danger_signals.py)):** Quarantine/refusal requires **both** `Signal 1` (AST/pattern match against known defect motifs) **and** `Signal 2` (independent `HOST_OBSERVERS` danger witness such as test failure, digest mismatch, or contract violation). A single-signal pattern hit without host danger (`TWO_SIGNAL_COLLAPSE` guard) cannot trigger lockdown, preventing regex-only false-positive paralysis.
- **Thymus Central Tolerance ([thymus.py](../pfp/eis/domain/thymus.py)):** Candidate antibodies/rules pass `screen_rules()` against a sealed panel of valid "self" artifacts (`SelfPanel` / `self_panel.json` in `pfp/domain/immune/`). Any detector matching clean self-code undergoes negative selection (apoptosis) before admission.
- **Allosteric Quorum Consensus ([allostery.py](../pfp/eis/domain/allostery.py)):** Requires cooperative quorum agreement across multiple independent detectors using exact rational Hill-function thresholds (`Fraction`, e.g., $H(2)=1/2$, $H(3)=81/97$) so a noisy single detector cannot saturate the system.
- **Peripheral Treg Tolerance ([treg.py](../pfp/eis/domain/treg.py)):** Suppresses benign variance alarms when global defect energy $\Phi_1 = 0$, preventing over-reaction to harmless stylistic or formatting differences.
- **Clonal Selection ([clonal_selection.py](../pfp/eis/domain/clonal_selection.py)) & Anergy ([anergy.py](../pfp/eis/domain/anergy.py)):** Amplifies detectors that successfully catch real host-confirmed failures while driving chronically misfiring detectors (repeated `Signal 1` without `Signal 2`) into anergic inactivation.
- **Pharmacy Seeding & Operator Admission ([pharmacy_seeder.py](../pfp/eis/domain/pharmacy_seeder.py), [antibody_admission.py](../pfp/eis/use_cases/antibody_admission.py)):** `PharmacySeeder` and `record_reproduced_failure` bind reproduced failures into candidate antibodies, which require explicit operator/gate admission (`admit_antibody_by_operator`) before activating in `BoundImmuneStoreV1`.

### 4.2 Caller Feedback Loop, 7-Point Turn Wiring & Runtime Integration
- **PR #134 Closed-Loop Wiring ([eis_caller_feedback_study_and_roadmap.md](../pfp/docs/eis_caller_feedback_study_and_roadmap.md), [caller_feedback.py](../pfp/pfp_core/caller_feedback.py)):** Addressed four motions connecting offline `eis/` to live callers:
  1. `LearningEvidencePreimageV1`: binds candidate learning updates to concrete preimage evidence;
  2. `screen_caller_turn` over `BoundImmuneStoreV1`: screens live caller turns against admitted antibodies (`pfp_core/immunity.py` `decide()` two-signal table);
  3. Act III integration (`execute_act3_epistemic_sieve` in `ops/adversary/`);
  4. Lineage feedback (`PromptFamilyRecordV1` + `spawn_antibody_constrained_child` / `verify_lineage_cure`).
- **7-Point Turn-Loop Coordinator ([turn_loop_wiring.py](../pfp/pfp/domain/immune/turn_loop_wiring.py)):** Parallel to `eis/`, `pfp/domain/immune/` wires seven sequential immune checkpoints (`MhcPresentationWindow` sliding `64/32` epitope slices -> `ThymusGate` -> `TregSupervisor` -> `AllostericQuorumGate` -> `KineticProofreader` Hopfield-Ninio multi-step delay -> `TwoSignalDangerGate` -> `ComplementCascade` bounded effector budget `max_recruitment_budget=10`).
- **Cemetery Retrieval & Anti-Skills:** Reproduced failures and falsified hypotheses are archived into structured anti-skills and cemetery DAG logs (`ops/_ic/cdc/antibodies/`, `eis/antiskills/`, `core_prompt_civilization/src/pharmacy.rs`, `pfp_cli` 13 detectors) so retracted failure patterns are screened before re-proposal.

### 4.3 `SCORING.md` v2.0.0 & Policy Enforcement
[SCORING.md](../pfp/SCORING.md) defines the repository's deterministic weakest-link grading standard (`urn:pfp:schemas:code-scoring-record:v2`):
- Covers `9` language profiles (`Rust`, `Python`, `Lean 4`, `TypeScript/JS`, `C/C++`, `Go`, `Shell`, `SQL`, `Config/YAML/JSON`).
- Evaluates **5 weakest-link gates (`G1`–`G5`)** across levels `L1`–`L5`, where overall grade equals the minimum gate reached: e.g., [governance/policy.json](../pfp/governance/policy.json) enforces a completed `L4D` floor for runtime code and `L2D` for tests (with pre-existing files grandfathered under `governance/baseline.json`).
- Defines `18` calibration scenarios and enforces an honest mutation survival denominator accounting for unrun/inconclusive mutants:
  $$R = \frac{\text{Killed}}{\text{Killed} + \text{Survived} + \text{Inconclusive} + \text{Unrun}}$$

---

## 5. Prompt Civilization, Families, Societies & Operads (`PCIV`, `actors/`, `institutions/`, `operads/`)

### 5.1 Prompt Families & Canalized Core vs. Plastic Scaffold (`pciv/`)
Documented in [pciv/documentation/README.md](../pfp/pciv/documentation/README.md) and typed in [pciv/domain/models.py](../pfp/pciv/domain/models.py), `PCIV` models prompts as evolvable genomes under strict invariants:
- **Genome vs. Execution Separation:** `PromptGenomeV1` stores static template identity and invariants separately from `ExecutionOccurrenceV1` (one concrete run on one task input), stopping prompt evaluations from overwriting template identity.
- **Canalized Core vs. Plastic Scaffold (`ProtectedSpanV1`, [forge.py](../pfp/pciv/use_cases/forge.py)):** Prompts are partitioned into **canalized spans** (`ProtectedSpanV1` — non-negotiable refusal instructions, schema contracts, `Terms` headers) and a **plastic scaffold** (tunable framing, examples, orderings). `PromptMutationEngineV1` and `ProtectedSpanEvolutionV1` permit automated variation on the plastic scaffold while holding protected spans invariant unless explicitly migrated under `PromptFamilyRecordV1`.
- **Two-Graph Lineage (`LineageGraphV1`, [genealogy.py](../pfp/pciv/use_cases/genealogy.py)):** Strictly separates causal **Inheritance edges** (parent genome -> child genome) from non-causal **RetrievedPrecedent** links (retrieved inspiration/exemplars), preventing retrieved examples from acquiring genealogical inheritance rights or taint.

### 5.2 Lamarckian Retro-Inheritance, Pareto Selection, PageRank, Reserves & Taint
- **Lamarckian Retro-Inheritance ([lamarckian_loop.py](../pfp/pciv/use_cases/lamarckian_loop.py), [transitive_immunity.py](../pfp/pciv/use_cases/transitive_immunity.py)):** When a prompt family encounters a host-verified failure, `LamarckianLoopService` converts the bound antibody into an explicit constraint via `spawn_antibody_constrained_child`. Descendants query `load_active_lineage_antibodies()` across ancestor hops `1..10` with geometric decay $(1/2)^d$ (`Fraction`), and `verify_lineage_cure()` confirms the child eliminates the parent's defect before inheriting elevated lineage standing.
- **Exact Rational Pareto Selection ([fitness.py](../pfp/pciv/use_cases/fitness.py)):** `ParetoFrontSelectorV1` and `OperationalWorkflowQuotientV1` rank prompt families over exact `Fraction` coordinates (verified pass rate, token/step cost, defect rate) without floating-point scalarization distortion.
- **Inverse Lineage PageRank ([rank.py](../pfp/pciv/use_cases/rank.py), [level_05_inverse_lineage_pagerank.md](../pfp/pciv/documentation/levels/level_05_inverse_lineage_pagerank.md)):** Computes ancestral utility $r_{\text{inv}} \in \mathbb{Q}^N$ by diffusing credit backward from verified descendants along inheritance edges modulated by exact verified pass fraction $q_c = \text{passes}/(\text{passes}+\text{failures}) \in \mathbb{Q}$ (`core.spectral.pagerank.v2`), solved exactly via `ExactRowReductionSolverV1` (`RustSymbolGameHost`). Explicitly carries `AuthorityEffect: None` (used only to allocate human inspection budget).
- **60/30/10 Ecological Reserves ([research_selection.py](../pfp/pciv/use_cases/research_selection.py), [pfp_core/civilization.py](../pfp/pfp_core/civilization.py)):** `PopulationPolicyV1` / `select()` reserves selection slots at a `60%` exploitation (observed top-ranked admitted frontier) / `30%` exploration (new mutations/crosses) / `10%` ecological sanctuary (older/diverse families) ratio so short-term benchmark optimization cannot monoculture the prompt pool.
- **Least-Fixed-Point Causal Taint (`FixedPointLineageTaintEngineV1`):** Propagates verified defect/compromise taint forward along `Inheritance` edges (never across `RetrievedPrecedent`) to quarantine compromised prompt lineages deterministically.
- **Societies (`PromptFamilyRecordV1`, `PromptSocietyV1`, `PromptCivilizationV1`, [society.py](../pfp/pciv/domain/society.py)):** Registers typed prompt families, societies, and civilization-level records under `oeeis:registry:v1`.

### 5.3 `actors/`, `institutions/` & Dual-Era `operads/`
- **`actors/` & `institutions/` ([actors/README.md](../pfp/actors/README.md), [institutions/README.md](../pfp/institutions/README.md)):** Both directories are **`v0.0` architecture placeholders** containing only `README.md` (`1` file each) describing intended multi-agent actor and institutional council layers; all executable society/council logic resides in `pciv/domain/society.py` and `ops/governance/sentinel_councils/` rather than under `actors/` or `institutions/`.
- **`operads/` ([operads/README.md](../pfp/operads/README.md), [operads_redesign.md](../pfp/operads/operads_redesign.md)):** Contains two distinct eras side-by-side:
  1. **Typed 10-Colour Kernel (`C_10`) & Skill Operad Catalog:** `v0.0` kernel across Lean 4.33.0 (`52` theorems), Python (`28` tests), and Rust (`25` tests), alongside the `.agents`/skill operad capability catalog compiled to `operads/skill_operad/json/capability_catalog.v1.json` (queried by `pfp licence` / `pfp export --mcp`).
  2. **Legacy `operads/` Retirement Plan:** As documented in `operads_redesign.md` (lines `258`–`260`), slices `4a`–`4i` migrated `36` `HostedFamily` workflows onto the Rust `pfp_operad` host alongside `3` CLI-backed `WorkflowFamily` workflows (`WF55`–`WF57` invoking `pfp_operad` subcommands `witness`/`trial`/`ledger`/`run`/`repair`), while `9` pure-Python `WorkflowFamily` classes (`WF15`, `WF19`, `WF22`, `WF28`, `WF34`, `WF37`, `WF41`, `WF49`, `WF51`) and Slice `5` (retirement of legacy `operads/` shims) remain pending (`anomalon` `[MAIN_ea049b0a]` later ported `6` more to reach `42` `HostedFamily` + `3` pure-Python + `3` CLI-backed = `48` total).

---

## 6. Remaining Subsystems Overview

- **`pfp/` (`5,790` files) & `pfp_core/` (`61` files):** `pfp/` holds the installable Python package, standalone `WF1`–`WF5` workflows, `pfp/domain/immune/`, and `pfp/domain/tower/grammar.py` (`MSS-N` packet parser: `Diff`, `Atom`, `App`). `pfp_core/` holds the five-seam `llm_mechanisms.py`, `caller_feedback.py`, `immunity.py`, `civilization.py`, `exclusions.py`, `funnel_v1rc.py`, `outer_loop_v1rc.py`, and `workflow_families/` (`layer1`–`layer9`, `learning`, `candidates`, `repair`).
- **`pfp_lab/` (`68` files, [pfp_lab/README.md](../pfp/pfp_lab/README.md)) & `pfp_data/` (`35` files):** `pfp_lab/` houses experimental harnesses and replay probes; `pfp_data/` holds prompt seeds and benchmark packets (`owe_200.md`, `owe200_*`, `prompt_*.md`, `seed_01_fugu_ultra.md`, `chalmers_stalk_miner_minimax.md`).
- **`workflows/` (`13,155` files) & `dag/` (`3,715` files):** Top-level orchestration definitions, task fixtures, DAG dependency definitions ([workflows/dag/README.md](../pfp/workflows/dag/README.md)), `45` historical perturbations ([workflows/library/README.md](../pfp/workflows/library/README.md)), and standalone experiment/benchmark folders (`wf50`–`wf54`).
- **`code/rust/` (`4,352` files, `42` workspace members in [Cargo.toml](../pfp/code/rust/Cargo.toml)) & `lean4/` (`20` files):** Rust houses `constants` through `pfp_runtime` (`core_epistemic_immune_system`, `core_prompt_civilization`, `core_operads`, `core_operad_canon`, `core_adversary`, `core_local_green_global_red_lggr`, `core_wdp`, `pfp`, `pfp_cli`, `pfp_immune`, `pfp_operads`, `pfp_runtime`, and domain math crates). `lean4/` contains `AxiomCensus.lean`, `FidelityAdequacy.lean`, `FunnelCompressionClosure.lean`, `LiftPatchSemantics.lean`, `OperationTreeFold.lean`, `PrimitiveDifference.lean`, `RemainingClaimClosure.lean`, `SLevel.lean`, `ShadowBoundary.lean`, `Sweeper.lean`, `TowerZeta.lean`, `TypedPacketShadow.lean`, `FunnelCompressionClosure.contract.score.json`, `axiom_report.txt`, `lake-manifest.json`, `lakefile.lean`, `lean-toolchain`, `provenance.json`, `README.md`, and `.gitignore`.
- **`contracts/` (`2` files), `governance/` (`371` files, [governance/README.md](../pfp/governance/README.md)) & `tests/integration/` (`57` files):** `contracts/schema/` pins `receipt.v1.schema.json` and `scenario.v1.schema.json`; `governance/` manages `SCORING.md` `policy.json` (`L4D`/`L2D` gates) and `baseline.json`; `tests/integration/` tests end-to-end loops such as [test_eis_caller_feedback_loop.py](../pfp/tests/integration/test_eis_caller_feedback_loop.py).
- **`ops/` (`851` files):** Pre-deposit monorepo bridge containing `_ic` (`1`), `adversary` (`311`), `applications` (`19`), `education` (`2`), `engine` (`43`, pre-relocation `crates_rs/`), `governance` (`177`), `lean4` (`4`), `operating_system` (`56`), `operations` (`128`), `product_planning_office` (`13`), `research_papers` (`88`), and `scripts` (`1`).
- **`atlas/archive/pfp/` (`4,803` files):** Historical research monographs `000`–`021` (e.g., `005` practitioner's field manual, `006` EIS & cemetery DAG mining, `009` adversarial dialectics, `015`–`021` composition, compression, operadic repair, and workflow DAG math), plus `publication/` and `tools/`.
- **`docs/` (`9` files), `plans/` (`8` files), `experiments/p1_rewrite_ab/` (`15` files), `prior_omega_reconstruction/` (`13` files):** Architecture decisions, PR #134 studies/reviews ([eis_pciv_overnight_report.md](../pfp/docs/reviews/eis_pciv_overnight_report.md), [eis_pciv_review.md](../pfp/docs/reviews/eis_pciv_review.md)), `00`–`07` planning docs, prompt rewrite A/B experiments, and colliding pre-deposit `omega_codex` artifacts.

---

## 7. Observed Smells, Duplication, Drift & Open Residuals

1. **Triplicate / Quadruplicate Immune Logic (`K4` in `eis_pciv_review.md`):** Independent immune gate implementations exist in `eis/domain/`, `pfp/domain/immune/`, `pfp_core/immunity.py`, and Rust `pfp_immune` / `core_epistemic_immune_system`, creating semantic drift risk between Python turn drivers and `pfp_immune` hosts.
2. **Rust Crate Ownership Split (`D-wo_005-1`, [rust_ownership_ruling_2026-11-16.md](../pfp/docs/governance/rust_ownership_ruling_2026-11-16.md)):** `9` Rust crates are duplicated between `anomalon` and `experiments/pfp/code/rust/`. The ruling assigns runtime crates (`pfp_runtime`, `pfp`, `core_adversary`) to `anomalon` and EIS/PCIV/operad crates (`core_epistemic_immune_system`, `core_prompt_civilization`, `core_operads`, `core_operad_canon`, `pfp_operads`) to `pfp`, with `pfp_immune` flagged `(c)` for shared reconciliation.
3. **Pre-Deposit `crates_rs` Path Drift (`K9`):** `ops/engine/crates_rs/` (`43` files) duplicates `code/rust/` paths under an older directory layout referenced by legacy `ops/` imports.
4. **Partial `pfp_operad` Migration (`operads_redesign.md`):** Slices `4a`–`4i` ported `36` `HostedFamily` workflows in `pfp_core/workflow_families/` (plus `3` CLI-backed `WorkflowFamily` workflows `WF55`–`WF57` invoking `pfp_operad` subcommands), leaving `9` pure-Python `WorkflowFamily` classes (`WF15`, `WF19`, `WF22`, `WF28`, `WF34`, `WF37`, `WF41`, `WF49`, `WF51`) and Slice `5` (retirement of legacy `operads/` modules) pending (`anomalon` `[MAIN_ea049b0a]` later reached `42` `HostedFamily` + `3` pure-Python + `3` CLI-backed = `48`).
5. **Offline `EIS`/`PCIV` Zero-Delta Under `TwoSignalDangerGate` (`WF53`):** Because `Signal 2` requires genuine host failure witnesses, running `pfp_eis_pciv_regulated` against purely static offline traces produces `0` measurable delivery change over public-check baselines, even though context compression reduces tokens `4`–`11x`.
6. **Pre-Existing Custody Drift in `WF52`:** [wf52 README](../pfp/workflows/wf52_finite_qm_benchmark/README.md) documents an unresolved `NATIVE_BINARY_CHANGED` custody path mismatch (`dag\benchmark\...`) inherited from commit `2ee3083e2`.
7. **`actors/` & `institutions/` Remain `v0.0` Stubs:** Both top-level directories contain only `README.md`, with zero tests or executable society modules inside them.
8. **Legacy `ops/` Test Coupling:** Tests written against `ops/operating_system` or `core_symbol_game` assume PYTHONPATH bindings configured in `experiments/pfp/pyproject.toml` / `conftest.py` and skip or fail if invoked outside that layout.

---

## 8. Complete Subsystem & File Inventory

### 8.1 Workflows `WF1`–`WF57` Explicit Matrix

Sources: [workflows/README.md](../pfp/workflows/README.md), [workflows/dag/README.md](../pfp/workflows/dag/README.md), [pfp/workflows/README.md](../pfp/pfp/workflows/README.md), [pfp_core/workflow_families/registry.py](../pfp/pfp_core/workflow_families/registry.py), and [operads/operads_redesign.md](../pfp/operads/operads_redesign.md). Note: `registry.load()` registers `48` family classes (`36` `HostedFamily`, `9` pure-Python `WorkflowFamily`, and `3` CLI-backed `WorkflowFamily` classes in `WF55`–`WF57` calling `pfp_operad` subcommands `witness`/`trial`/`ledger`/`run`/`repair`); `WF1`–`WF5`, `WF50`, and `WF52`–`WF54` have standalone runners.

| ID | Name / Class (`WorkflowFamily`) | Module / Entrypoint | Base / Host Status & Mechanism |
|---|---|---|---|
| **WF1** | Typed answer | [pfp/workflows/wf0001/workflow.py](../pfp/pfp/workflows/wf0001/workflow.py) | Standalone (`pfp-wf1`); `HIDDEN_KEYS` redaction, integer-sum judge (`pfp_operad`). |
| **WF2** | Full slots | [pfp/workflows/wf0002/workflow.py](../pfp/pfp/workflows/wf0002/workflow.py) | Standalone (`pfp-wf2`); full `slot_catalogue.json` coverage + `operad_candidates` + `ddc_moves` (`pfp_operad`). |
| **WF3** | Mine, then solve | [pfp/workflows/wf0003/workflow.py](../pfp/pfp/workflows/wf0003/workflow.py) | Standalone (`pfp-wf3`); zero-digit `MiningContract` pre-pass feeding `pfp_mined_attachment` (`pfp_operad`). |
| **WF4** | Five agents + LGGR | [pfp/workflows/wf0004/workflow.py](../pfp/pfp/workflows/wf0004/workflow.py) | Standalone (`pfp-wf4`); Local-Green-Global-Red cross-shard gluing via `LggrGluingAdapter` (`pfp_operad`). |
| **WF5** | Checked rewrite | [pfp/workflows/wf0005/workflow.py](../pfp/pfp/workflows/wf0005/workflow.py) | Standalone (`pfp-wf5`); closed `"Calculate the exact sum of ..."` parser/renderer ([rewrite.py](../pfp/pfp/workflows/wf0005/rewrite.py)) & `failure_ledger` (`pfp_operad`). |
| **WF6** | Dialect sweep (`DialectSweep`) | [layer4.py](../pfp/pfp_core/workflow_families/layer4.py) | `HostedFamily` (`pfp_operad`); poses each seed item in $k$ query-preserving dialects under one checker. |
| **WF7** | Typed refusal (`TypedRefusal`) | [layer1.py](../pfp/pfp_core/workflow_families/layer1.py) | `HostedFamily` (`pfp_operad`); solves $Ax=b$ exactly or refuses with the code predicted by rank tests. |
| **WF8** | Staged sealed packets (`StagedSealedPackets`) | [layer4.py](../pfp/pfp_core/workflow_families/layer4.py) | `HostedFamily` (`pfp_operad`); runs declared stages and seals each stage packet prior to the next stage. |
| **WF9** | Bounded check-and-repair (`BoundedCheckAndRepair`) | [layer2.py](../pfp/pfp_core/workflow_families/layer2.py) | `HostedFamily` (`pfp_operad`); checks, returns only typed residual, caps repairs at $L$. |
| **WF10** | Local-to-global obstruction certificate (`ObstructionCertificate`) | [layer3.py](../pfp/pfp_core/workflow_families/layer3.py) | `HostedFamily` (`pfp_operad`); glues local edge-cochain sections into a global potential or obstruction certificate. |
| **WF11** | Dual-certificate synthesis (`DualCertificateSynthesis`) | [layer3.py](../pfp/pfp_core/workflow_families/layer3.py) | `HostedFamily` (`pfp_operad`); certifies LP optimum with exact dual or infeasibility with a Farkas vector. |
| **WF12** | Mechanism-control arms (`MechanismControlArms`) | [layer5.py](../pfp/pfp_core/workflow_families/layer5.py) | `HostedFamily` (`pfp_operad`); evaluates mechanism arm against matched null and random controls on fixed items. |
| **WF13** | Exact-domain capsule battery (`ExactDomainCapsuleBattery`) | [layer2.py](../pfp/pfp_core/workflow_families/layer2.py) | `HostedFamily` (`pfp_operad`); runs a battery of exact-domain capsules under registered checkers. |
| **WF14** | Immune failure classification (`ImmuneFailureClassification`) | [layer6.py](../pfp/pfp_core/workflow_families/layer6.py) | `HostedFamily` (`pfp_operad`); classifies refused runs into epitopes and admits detector rules on two signals. |
| **WF15** | Adversary tribunal (`AdversaryTribunal`) | [layer7.py](../pfp/pfp_core/workflow_families/layer7.py) | `WorkflowFamily` (pure-Python); prosecutor and defender commit before revealing under host model-check ruling. |
| **WF16** | Substrate crosswalk (`SubstrateCrosswalk`) | [layer4.py](../pfp/pfp_core/workflow_families/layer4.py) | `HostedFamily` (`pfp_operad`); maps one finite task between two substrates requiring identical host verdicts. |
| **WF17** | Witnessed-difference programme (`WitnessedDifferenceProgramme`) | [layer4.py](../pfp/pfp_core/workflow_families/layer4.py) | `HostedFamily` (`pfp_operad`); requires separating formulas for differences and bisimulations for equivalences. |
| **WF18** | Dossier replay campaign (`DossierReplayCampaign`) | [layer6.py](../pfp/pfp_core/workflow_families/layer6.py) | `HostedFamily` (`pfp_operad`); replays frozen campaign dossier with zero model calls and exact grade reproduction. |
| **WF19** | Failure-derived rule transfer (`FailureDerivedRuleTransfer`) | [layer7.py](../pfp/pfp_core/workflow_families/layer7.py) | `WorkflowFamily` (pure-Python); admits extracted training failure rules only if they transfer to held-out tasks. |
| **WF20** | Derivation loop with lift grants (`DerivationLoopWithLiftGrants`) | [layer8.py](../pfp/pfp_core/workflow_families/layer8.py) | `HostedFamily` (`pfp_operad`); `WF9` repair loop augmented with structural lift grants on stalled defects. |
| **WF21** | Structural prompt rewriting (`StructuralPromptRewriting`) | [layer4.py](../pfp/pfp_core/workflow_families/layer4.py) | `HostedFamily` (`pfp_operad`); rewrites prompts strictly outside protected fences before solving. |
| **WF22** | Certified cost ladder (`CertifiedCostLadder`) | [layer7.py](../pfp/pfp_core/workflow_families/layer7.py) | `WorkflowFamily` (pure-Python); escalates cheap-to-expensive arms only after host refusal under one budget. |
| **WF23** | Judge-packet custody audit (`JudgePacketCustodyAudit`) | [layer4.py](../pfp/pfp_core/workflow_families/layer4.py) | `HostedFamily` (`pfp_operad`); audits file hashes, answer-free participant bytes, sealed checkers, stdout tags. |
| **WF24** | Pinned-token operational scratchpad (`PinnedTokenScratchpad`) | [layer2.py](../pfp/pfp_core/workflow_families/layer2.py) | `HostedFamily` (`pfp_operad`); loop holonomy with pinned edge tokens, exact scratchpad, two agreeing checkers. |
| **WF25** | Hierarchical decimation (`HierarchicalDecimation`) | [layer3.py](../pfp/pfp_core/workflow_families/layer3.py) | `HostedFamily` (`pfp_operad`); decimates tree and degree-2 cochain graph parts preserving cycle residuals. |
| **WF26** | Multi-round antibody dialogue (`MultiRoundAntibodyDialogue`) | [layer7.py](../pfp/pfp_core/workflow_families/layer7.py) | `HostedFamily` (`pfp_operad`); converts host-classified failures into typed negative constraints for later rounds. |
| **WF27** | Hinted retraction with a stationary-loop detector (`HintedRetraction`) | [layer3.py](../pfp/pfp_core/workflow_families/layer3.py) | `HostedFamily` (`pfp_operad`); `WF9` repair loop with answer-free structural hints and stationary-loop stop. |
| **WF28** | Eight-role audit dialogue (`EightRoleAuditDialogue`) | [layer8.py](../pfp/pfp_core/workflow_families/layer8.py) | `WorkflowFamily` (pure-Python); eight fixed-order roles repair a potential decided by host defect. |
| **WF29** | Checker synthesis scored by mutation kill rate (`CheckerSynthesisMutationKill`) | [layer4.py](../pfp/pfp_core/workflow_families/layer4.py) | `HostedFamily` (`pfp_operad`); scores proposed checker by mutation kill rate after valid-case passage. |
| **WF30** | Constraint-forcing anti-recitation (`ConstraintForcingAntiRecitation`) | [layer1.py](../pfp/pfp_core/workflow_families/layer1.py) | `HostedFamily` (`pfp_operad`); sorting network under constraints broken by memorized textbook networks. |
| **WF31** | Multi-agent tournament with held-out cross-validation (`HeldOutTournament`) | [layer1.py](../pfp/pfp_core/workflow_families/layer1.py) | `HostedFamily` (`pfp_operad`); proposers fit public training share and host scores sealed held-out share. |
| **WF32** | Claim-scoped receipt (`ClaimScopedReceipt`) | [layer2.py](../pfp/pfp_core/workflow_families/layer2.py) | `HostedFamily` (`pfp_operad`); admits each atomic claim only via its own checker and evidence digest. |
| **WF33** | Recursive re-entry with shared fuel (`RecursiveReentryWithSharedFuel`) | [layer9.py](../pfp/pfp_core/workflow_families/layer9.py) | `HostedFamily` (`pfp_operad`); splits repair into child derivations sharing one fuel counter and budget. |
| **WF34** | Future-faithful compression and bounded context (`FutureFaithfulCompression`) | [layer8.py](../pfp/pfp_core/workflow_families/layer8.py) | `WorkflowFamily` (pure-Python); compresses repair history to root, champion, two recent attempts, evidence refs. |
| **WF35** | Proposal-channel comparison (`ProposalChannelComparison`) | [layer6.py](../pfp/pfp_core/workflow_families/layer6.py) | `HostedFamily` (`pfp_operad`); compares proposal channels under one fixed host check on reply bytes only. |
| **WF36** | Guarded staged slot materialisation (`GuardedStagedSlotMaterialisation`) | [layer5.py](../pfp/pfp_core/workflow_families/layer5.py) | `HostedFamily` (`pfp_operad`); Stage 1 fills typed cochain slots; complete guard with one retry gates Stage 2. |
| **WF37** | Evidence-bound harness evolution (`EvidenceBoundHarnessEvolution`) | [layer8.py](../pfp/pfp_core/workflow_families/layer8.py) | `WorkflowFamily` (pure-Python); replaces incumbent harness only on untainted, Pareto-front private evidence. |
| **WF38** | Diagnostic-trace proposal selection (`DiagnosticTraceSelection`) | [layer3.py](../pfp/pfp_core/workflow_families/layer3.py) | `HostedFamily` (`pfp_operad`); ranks candidate repairs by host defect recomputation, never model score. |
| **WF39** | Authority firewall gate (`AuthorityFirewallGate`) | [layer5.py](../pfp/pfp_core/workflow_families/layer5.py) | `HostedFamily` (`pfp_operad`); accepts reply only when every guard in the vector passes. |
| **WF40** | Restart boundary after exhausted repair (`RestartBoundaryAfterExhaustedRepair`) | [layer9.py](../pfp/pfp_core/workflow_families/layer9.py) | `HostedFamily` (`pfp_operad`); after positive-residual exit, takes exact cochain-admitted boundary action. |
| **WF41** | Detector adequacy and two-signal admission (`DetectorAdequacyTwoSignal`) | [layer7.py](../pfp/pfp_core/workflow_families/layer7.py) | `WorkflowFamily` (pure-Python); admits detector only with complete calibration record and two signals. |
| **WF42** | Reasoning-trace validation (`ReasoningTraceValidation`) | [layer5.py](../pfp/pfp_core/workflow_families/layer5.py) | `HostedFamily` (`pfp_operad`); extracts claim graph from trace and certifies either claim graph or obstruction. |
| **WF43** | Gate-honesty and answer-free leak audit (`GateHonestyAudit`) | [layer5.py](../pfp/pfp_core/workflow_families/layer5.py) | `HostedFamily` (`pfp_operad`); replays answer-free probes against a gate and refuses any gate passing one. |
| **WF44** | Exact certificate presets (`ExactCertificatePresets`) | [layer4.py](../pfp/pfp_core/workflow_families/layer4.py) | `HostedFamily` (`pfp_operad`); type-checks and evaluates certificates against registered exact schemas. |
| **WF45** | Finite terminal selector and plenitude test (`FiniteTerminalSelector`) | [layer2.py](../pfp/pfp_core/workflow_families/layer2.py) | `HostedFamily` (`pfp_operad`); selects within declared finite candidate family or states why none is unique. |
| **WF46** | Boundary sufficiency and gluing diagnostic (`BoundarySufficiency`) | [layer3.py](../pfp/pfp_core/workflow_families/layer3.py) | `HostedFamily` (`pfp_operad`); tests whether boundary packets between patch agents decide global consistency. |
| **WF47** | Resumable bounded frontier search (`ResumableFrontierSearch`) | [layer3.py](../pfp/pfp_core/workflow_families/layer3.py) | `HostedFamily` (`pfp_operad`); bounded sign-gauge search in deterministic batches under one ledger. |
| **WF48** | Commit-reveal with a hostile mutation gate (`CommitRevealMutationGate`) | [layer5.py](../pfp/pfp_core/workflow_families/layer5.py) | `HostedFamily` (`pfp_operad`); commits artifact before reveal, then requires two checkers to kill every mutant. |
| **WF49** | Query-preservation stage and mode campaign (`QueryPreservationCampaign`) | [layer8.py](../pfp/pfp_core/workflow_families/layer8.py) | `WorkflowFamily` (pure-Python); runs staged sealed packets through mode lanes preserving original query. |
| **WF50** | Repo hygiene | [workflows/wf50_repo_hygiene/README.md](../pfp/workflows/wf50_repo_hygiene/README.md) | Standalone maintenance workflow (`Sonnet` survey -> `Opus` review -> `Fable` execute). |
| **WF51** | Exclusion hypotheses with cheapest falsifiers (`ExclusionHypothesisRetest`) | [layer7.py](../pfp/pfp_core/workflow_families/layer7.py) | `WorkflowFamily` (pure-Python); treats "don't search here" exclusions as hypotheses, tests disagreements via `exclusions.py`. |
| **WF52** | Finite-QM benchmark | [workflows/wf52_finite_qm_benchmark/README.md](../pfp/workflows/wf52_finite_qm_benchmark/README.md) | Standalone live benchmark (`24` runs, `USD 0.055614`, best `88/100`; custody drift note). |
| **WF53** | Industry replacement benchmark | [workflows/wf53_industry_replacement_benchmark/README.md](../pfp/workflows/wf53_industry_replacement_benchmark/README.md) | Standalone `6`-arm sandboxed policy benchmark; `0` offline EIS/PCIV delta, `4`–`11x` token reduction. |
| **WF54** | Five-seam mechanism showcase | [workflows/wf54_five_seam_mechanism_showcase/README.md](../pfp/workflows/wf54_five_seam_mechanism_showcase/README.md) | Standalone offline showcase exercising Seams `1`–`5` in `llm_mechanisms.py`. |
| **WF55** | Failure ledger with trial-gated rules (`FailureLedgerTrialGatedRules`) | [learning.py](../pfp/pfp_core/workflow_families/learning.py) | `WorkflowFamily` (CLI-backed via `pfp_operad` `ledger`/`trial`/`judge` subcommands); replays hash-chained failure ledger. |
| **WF56** | Host-run operad candidates (`HostRunOperadCandidates`) | [candidates.py](../pfp/pfp_core/workflow_families/candidates.py) | `WorkflowFamily` (CLI-backed via `pfp_operad` `run`/`judge` subcommands); types & executes candidate bodies on sealed probes. |
| **WF57** | Host-tested patch repair (`HostTestedPatchRepair`) | [repair.py](../pfp/pfp_core/workflow_families/repair.py) | `WorkflowFamily` (CLI-backed via `pfp_operad` `repair`/`ledger` subcommands); tests unified diffs on isolated working copy. |

### 8.2 Top-Level Subsystem Inventory (`experiments/pfp/`)

Total git-tracked inventory: **`35,956` files** (`35,943` files across `22` subdirectories + `13` root files: `.gitattributes`, `.gitignore`, `AGENTS.md`, `CLAUDE.md`, `GEMINI.md`, `IMPORT.md`, `LICENSE`, `README.md`, `SCORING.md`, `SHA256SUMS`, `conftest.py`, `pyproject.toml`, `report.json`).

| Directory / Root File | File Count | Role & Key Entrypoints |
|---|---|---|
| Root config & docs | `13` | `.gitattributes`, `.gitignore`, `CLAUDE.md`, `LICENSE`, `SHA256SUMS`, `report.json`, [README.md](../pfp/README.md), [IMPORT.md](../pfp/IMPORT.md), [SCORING.md](../pfp/SCORING.md), [GEMINI.md](../pfp/GEMINI.md), [AGENTS.md](../pfp/AGENTS.md), [pyproject.toml](../pfp/pyproject.toml), [conftest.py](../pfp/conftest.py) |
| `workflows/` | `13,155` | [workflows/README.md](../pfp/workflows/README.md), [workflows/dag/README.md](../pfp/workflows/dag/README.md), [workflows/library/README.md](../pfp/workflows/library/README.md), `wf50`–`wf54` dirs |
| `pfp/` | `5,790` | [pfp/workflows/README.md](../pfp/pfp/workflows/README.md), [pfp_prompt.py](../pfp/pfp/use_cases/pfp_prompt.py), [pfp_proposal.py](../pfp/pfp/use_cases/pfp_proposal.py), [grammar.py](../pfp/pfp/domain/tower/grammar.py), [turn_loop_wiring.py](../pfp/pfp/domain/immune/turn_loop_wiring.py) |
| `atlas/` | `4,803` | `atlas/archive/pfp/000`–`021` (e.g., [005 README](../pfp/atlas/archive/pfp/005_pfp_practitioners_field_manual/README.md), [021 paper.md](../pfp/atlas/archive/pfp/021_pfp_workflow_dag_process_and_mathematics/paper.md)) |
| `code/` | `4,352` | [code/rust/Cargo.toml](../pfp/code/rust/Cargo.toml) (`42` workspace members), [pfp_cli/README.md](../pfp/code/rust/pfp_cli/README.md), `pfp_operads`, `pfp_immune`, `core_prompt_civilization` |
| `dag/` | `3,715` | Top-level derivation/process DAG definitions & snapshots |
| `operads/` | `2,190` | [operads/README.md](../pfp/operads/README.md) (`v0.0` `C_10` 3-language kernel), [operads_redesign.md](../pfp/operads/operads_redesign.md), `skill_operad/` |
| `ops/` | `851` | `adversary` (`311`), `governance` (`177`), `operations` (`128`), `research_papers` (`88`), `operating_system` (`56`), `engine` (`43`), `applications` (`19`), `product_planning_office` (`13`), `lean4` (`4`), `education` (`2`), `_ic` (`1`), `scripts` (`1`) |
| `governance/` | `371` | [governance/README.md](../pfp/governance/README.md), [policy.json](../pfp/governance/policy.json), [baseline.json](../pfp/governance/baseline.json) |
| `eis/` | `282` | [eis/README.md](../pfp/eis/README.md), [danger_gate.py](../pfp/eis/domain/danger_gate.py), [thymus.py](../pfp/eis/domain/thymus.py), [allostery.py](../pfp/eis/domain/allostery.py), [treg.py](../pfp/eis/domain/treg.py), [pharmacy_seeder.py](../pfp/eis/domain/pharmacy_seeder.py) |
| `pciv/` | `144` | [pciv/documentation/README.md](../pfp/pciv/documentation/README.md), [models.py](../pfp/pciv/domain/models.py), [society.py](../pfp/pciv/domain/society.py), [lamarckian_loop.py](../pfp/pciv/use_cases/lamarckian_loop.py), [rank.py](../pfp/pciv/use_cases/rank.py) |
| `pfp_lab/` | `68` | [pfp_lab/README.md](../pfp/pfp_lab/README.md) (experimental verification harnesses & replay probes) |
| `pfp_core/` | `61` | [llm_mechanisms.py](../pfp/pfp_core/llm_mechanisms.py), [caller_feedback.py](../pfp/pfp_core/caller_feedback.py), [immunity.py](../pfp/pfp_core/immunity.py), [civilization.py](../pfp/pfp_core/civilization.py), [exclusions.py](../pfp/pfp_core/exclusions.py), `workflow_families/` |
| `tests/` | `57` | Integration suite including [test_eis_caller_feedback_loop.py](../pfp/tests/integration/test_eis_caller_feedback_loop.py) |
| `pfp_data/` | `35` | [owe_200.md](../pfp/pfp_data/owe_200.md), [seed_01_fugu_ultra.md](../pfp/pfp_data/seed_01_fugu_ultra.md), [chalmers_stalk_miner_minimax.md](../pfp/pfp_data/chalmers_stalk_miner_minimax.md) |
| `lean4/` | `20` | [lean4/README.md](../pfp/lean4/README.md) (`AxiomCensus.lean`, `FidelityAdequacy.lean`, `FunnelCompressionClosure.lean`, `LiftPatchSemantics.lean`, `OperationTreeFold.lean`, `PrimitiveDifference.lean`, `RemainingClaimClosure.lean`, `SLevel.lean`, `ShadowBoundary.lean`, `Sweeper.lean`, `TowerZeta.lean`, `TypedPacketShadow.lean`, `FunnelCompressionClosure.contract.score.json`, `axiom_report.txt`, `lake-manifest.json`, `lakefile.lean`, `lean-toolchain`, `provenance.json`, `.gitignore`) |
| `experiments/` | `15` | [p1_rewrite_ab/README.md](../pfp/experiments/p1_rewrite_ab/README.md) |
| `prior_omega_reconstruction/` | `13` | [prior_omega_reconstruction/README.md](../pfp/prior_omega_reconstruction/README.md) (`13` colliding pre-deposit `omega_codex` artifacts) |
| `docs/` | `9` | [eis_caller_feedback_study_and_roadmap.md](../pfp/docs/eis_caller_feedback_study_and_roadmap.md), [rust_ownership_ruling_2026-11-16.md](../pfp/docs/governance/rust_ownership_ruling_2026-11-16.md), [eis_pciv_overnight_report.md](../pfp/docs/reviews/eis_pciv_overnight_report.md), [eis_pciv_review.md](../pfp/docs/reviews/eis_pciv_review.md) |
| `plans/` | `8` | [00_master_pfp_migration_plan.md](../pfp/plans/00_master_pfp_migration_plan.md) through `07_oepfp_protocol_core_review_and_plan.md` |
| `contracts/` | `2` | [receipt.v1.schema.json](../pfp/contracts/schema/receipt.v1.schema.json), [scenario.v1.schema.json](../pfp/contracts/schema/scenario.v1.schema.json) |
| `actors/` | `1` | [actors/README.md](../pfp/actors/README.md) (`v0.0` placeholder only) |
| `institutions/` | `1` | [institutions/README.md](../pfp/institutions/README.md) (`v0.0` placeholder only) |
