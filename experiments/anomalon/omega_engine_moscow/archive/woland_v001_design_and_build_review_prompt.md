# `woland_v001` Design Review, Corpus Compression, Prize Test Plans & File-by-File Rust Build Prompt

This file contains two ready-to-use parts:
- **Part I** (copy-paste block below): The full instructions for Grok in `C:\Users\a343o\source\repos\omega_codex_1` on branch `chore/anomalon-moscow-woland-cleanup`.
- **Part II**: A structured Second-Opinion Review Prompt and 10-point scorecard you can hand to another model before sending Part I to Grok.

---

## PART I — Copy-Paste Prompt for Grok

```markdown
# WOLAND v001 — Progressive Design Review, Corpus Compression, Prize-Target Test Plans & File-by-File Rust Build Charter

**AuthorityEffect:** None.  
**authorized_by:** None.  
**GenesisEffect:** None.  
**Target Checkout & Branch:** `C:\Users\a343o\source\repos\omega_codex_1` on branch `chore/anomalon-moscow-woland-cleanup` (`9ddf0faee4` at handoff). Run `git rev-parse HEAD` and `git status --short` before reading or editing anything.

---

## 0. Non-Negotiable Ground Rules & Disk Corrections

1. **Primary Engineering Objective (Working Rust System First):**
   - Prose design outlines alone do not count as a working system. Every design iteration MUST culminate in a runnable, falsifiable `woland.exe` / CLI demonstration milestone backed by deterministic Rust tests and a recorded JSON `Receipt`.
   - Default `woland.exe` MUST stay a **thin zero-math binary** (`woland_protocol`, `woland_core`, `woland_cli`/`daemon`/`mcp`) with zero direct or transitive Cargo dependencies on quantum, Majorana, homology, holonomy, sheaf, number-theory, linear-algebra, or solver crates (`WCB-01`). Exact math and physics kernels live in optional feature-gated adapters (`woland_adapter_*`).
2. **Verified Path & Workspace Reality (Read Before Citing Paths):**
   - The Majorana prize paper folder on disk is `atlas\papers\006_quantum_mechanics_and_gravity\005_majorana` (there is **no** `007_majorana` folder on disk).
   - `experiments\anomalon\omega_engine_moscow\` holds `_design_docs` (`67` files), `cogops` (`43`), `docs` (`41`), `eis` (`80`), `government` (`20`), `operads` (`111`), `pciv` (`85`), `pfp_symbol_game` (`1,084`), `woland_v0000` (`906`), `woland_v0001` (`31`), plus root files `woland_retinue_v01_outline.md`, `woland_crate_boundary_review.md`, and `0_woland_retinue_solver.md`.
   - `code\rust\Cargo.toml` is the existing live Rust workspace (it already contains `code\rust\omega_engine\moscow\operads` and empty placeholder `code\rust\omega_engine\moscow\woland_retinue\.gitkeep`, plus live protocol/runtime crates `code\rust\protocol\{epistemic_immune_system,operad_canon,operads,pfp_immune,pfp_operads,prompt_civilization}` and `code\rust\runtime\symbol_host_runtime`).
   - `code\rust\anomalon\omega_engine\crates_rs\` contains `56` workspace crates plus `tests` (`3,202` `.rs` files).
   - Every new Rust crate is rooted at `src\rust\omega_engine\`.
   - Some new Rust already exists at `code\rust\omega_engine` (the live `moscow\operads` crate and the `moscow\woland_retinue` placeholder). Do not register a second live `omega_moscow_operads` member and do not regress live `code\rust\` crates.
   - Most existing Rust lives under `code\rust\` or the paths this prompt already links.
   - The crates are built again from the beginning into `src\rust\omega_engine`.
   - `code\rust\anomalon\omega_engine\crates_rs\` stays read-only prior art until a later human sign-off. It is not a move source.
3. **`Terms` Discipline (`holds_on`, `supplies_terms`, `Receipt`):**
   - Every design document, test plan, and migration step has force only on its declared `Terms`.
   - Use `Terms`, `holds_on`, `supplies_terms`, and `Receipt` in all newly written prose. Keep legacy Rust/YAML symbol identifiers (e.g., `HumanAdmissionApplierV1`, `CustodyTier::Admitted`, `OperadColour::admit`) inside backticks only when citing exact disk code.
   - Banned `Terms` substitutes (prohibited outside verbatim backticked code identifiers): `admission`, `admissions`, `admitting`, `presupposition`, `known condition`, `first principles`, `transcendental`.
4. **`AuthorityEffect: None` & Human Promotion Firewall:**
   - Every Woland CLI run, operad verdict, EIS screening result, PCiv mutation, and receipt emits `authority_effect: "None"`, `authorized_by: null` / `Literal[None]`, and keeps `AuthorityCeiling::TestOnly` (`DX1` open) until explicit offline human promotion (`HumanAdmissionApplierV1`).
   - `Woland::enforce()` fails closed as a diagnostic referral (`WolandRecommendation::ReferToBlackrod`); do not invent an automated promotion path.
5. **Claim Hygiene Fence:**
   - Banned promotional words (never use in prose or headings): `proves`, `guarantees`, `mathematically verifies`, `fundamentally`, `true intelligence`, `impossible`, `universal`, `flawless`, `perfectly`, `clearly`, `obviously`, `simply`, `merely`, `weaponized`.
   - Retain all negative and bounded empirical controls verbatim across every compressed revision: `WF52` (`24` runs, `0/24` error-free, `NATIVE_BINARY_CHANGED`), `WF53` (`0` offline delivery delta over `direct_with_public_checks`), `R2`–`R4` (`-0.001` in-prompt LGGR guidance vs `+0.268` host enforcement), and `COPP-v2-COMPACT` (`14.30x` lexical-only ratio, `pilot_008` non-semantic).
   - End **every** authored Markdown outline and design artifact with the 4-point Claim Hygiene Summary: *(1) What it supports, (2) What it does not support, (3) Narrowest defensible claim, (4) Next test needed*.
6. **Sign-Off-Gated Compression (Zero Premature Deletions):**
   - First inventory 100% of source docs, compress/condense them into the progressive outline series, verify zero dropped residuals or negative controls, and produce `DELETION_SIGN_OFF_PACKET.md`.
   - **Do NOT delete any source file** until explicit review sign-off approves both the compressed outlines and the deletion packet.
7. **Strict One-File-at-a-Time Rust Authorship (NO BULK MOVES):**
   - New files under `src\rust\omega_engine\` are written one file at a time.
   - **Forbidden:** folder `mv`, `cp -r`, wholesale crate copying, or writing multiple uncompiled files together. Do not wholesale-copy `code\rust\anomalon\omega_engine\crates_rs\` into `src\rust\omega_engine\`.
   - Each new file is audited (float firewall, `BoundaryRecord<8hex>` stripping, offline compile/lint/test) and logged in `src\rust\omega_engine\MIGRATION_LEDGER.tsv` before the next file starts.
   - Do not copy the stale pinned derivation JSON.
   - Cite `code\rust\anomalon\omega_engine\crates_rs\` and live `code\rust\` crates only as read-only prior art, not as files to move.
8. **Single-Build Serialization:**
   - Before running `cargo` or `lake`, check `Get-Process cargo,rustc,lake,lean -ErrorAction SilentlyContinue`. Defer if another heavy build is running; run at most one heavy local build at a time.

---

## 1. Phase 1 — Complete Disk Reading & Pre-Compression Inventory

Read and fact-check against actual disk files (record `[MISSING_SOURCE_SYMBOL]` wherever any earlier doc disagrees with disk):

### A. Original Design Baseline to Review & Revise
- `experiments\anomalon\omega_engine_moscow\woland_retinue_v01_outline.md`
- Companion Moscow specs:
  - `experiments\anomalon\omega_engine_moscow\woland_crate_boundary_review.md` (`WCB-01`..`WCB-08`, rejected `WCB-R1`..`WCB-R6`)
  - `experiments\anomalon\omega_engine_moscow\0_woland_retinue_solver.md` (WIR -> Repair -> Structure + 8-letter DDC tape)

### B. `woland_v0001\design\` & Prefix `00`..`90` Docs (Compress & Condense)
1. All `12` design docs in `experiments\anomalon\omega_engine_moscow\woland_v0001\design\`:
   - `00_design_index.md`, `01_modern_symbol_game_pfp.md`, `02_exact_operads_and_reuse.md`, `03_pciv_and_eis_lifecycle.md`, `04_ddc_cohomology_and_woland_tasks.md`, `05_autopoietic_swarm_architecture_and_prompts.md`, `p0_shared_spine_lock.md`, `p1_modern_symbol_game_pfp.md`, `p2_exact_operads_and_reuse.md`, `p3_pciv_and_eis_lifecycle.md`, `p4_ddc_cohomology_and_woland_tasks.md`, `p5_cross_pillar_seam_gluing.md`.
2. All `10` Markdown docs prefixed `00` through `90` in `experiments\anomalon\omega_engine_moscow\woland_v0001\`:
   - `00_index.md`, `01_woland_python_core_and_swarm.md`, `02_woland_retinue_gates_and_teamwork.md`, `03_woland_research_providers_and_digestion.md`, `04_woland_tests_and_evidence_ledger.md`, `05_rust_crates_woland_and_symbol_game.md`, `06_rust_crates_math_operads_immune_pciv.md`, `07_pfp_codex_strategies_workflows_eis_pciv.md`, `08_anomalon_pfp_and_cross_repo_evolution.md`, `90_decomposition_and_recomposition_blueprint.md`.
   - Cross-check with `woland_v0001\design.md`, `decomposition_manifest.yaml`, and `file_coverage_ledger.md`.

### C. `woland_v0000\woland_swarm\` Winning Stack & Sibling Moscow Subtrees
- Read `experiments\anomalon\omega_engine_moscow\woland_v0000\woland_swarm\`:
  `README.md`, `paper.md`, `decision_closure_register.md`, `losing_ideas.{md,yaml}`, `paper_claim_ledger.{md,yaml}`, `file_inventory.{md,tsv}`, `_survey\b1_alpha_v0.md`..`b4_myasi_genesis.md`, `0_asi\`, `code\`, `lean4\`.
- Inventory sibling directories under `experiments\anomalon\omega_engine_moscow\` (`_design_docs`, `cogops`, `docs`, `eis`, `government`, `operads`, `pciv`, `pfp_symbol_game`, `woland_v0000`) so every duplicate or superseded design doc is tracked.

### D. Required Inventory Artifact (Deliver First)
Write `experiments\anomalon\omega_engine_moscow\WOLAND_COMPRESSION_INVENTORY.tsv` (with a concise summary `.md`) covering **100%** of files under `experiments\anomalon\omega_engine_moscow\` with exact schema:
`relative_path | bytes | sha256 | category | surviving_invariants_or_residuals | absorbed_into_outline | disposition`
where `disposition` is strictly one of:
- `KEEP_ACTIVE`
- `ABSORBED_PENDING_SIGNOFF_DELETE`
- `DUPLICATE_PENDING_SIGNOFF_DELETE`
- `PRESERVE_FROZEN_ARCHIVE`

---

## 2. Phase 2 — Progressive Autopoietic Outline Series (`v01` Revised–`v05`, Extensible to `v10`)

Author progressive, tightly compressed outlines in `experiments\anomalon\omega_engine_moscow\`.
- **Mandatory minimum deliverables:** `woland_retinue_v01_outline.md` (revised) through `woland_retinue_v05_outline.md`.
- **Autopoietic extensions (`v06` through `v10`, max `10` total):** Author up to `woland_retinue_v10_outline.md` ONLY when each additional version compresses distinct source docs, introduces a concrete new closed-loop capability, specifies a runnable demo milestone, and ships an executable prize-target test plan + ≥3 hostile falsifiers. Never pad versions with repeated prose.

### Compression Map & Progressive Capability Ladder

| Version | Subsystem & Source Docs Compressed | Core Delta Over Previous Version & Open Items Targeted |
|---|---|---|
| **`woland_retinue_v01_outline.md` *(REVISED)*** | **Thin Zero-Math `woland.exe` Kernel, Constitution & `OPP-03` Relay:** Audits and updates your original `v01` against `woland_crate_boundary_review.md` (`WCB-01`..`WCB-08`, rejecting `WCB-R1`..`WCB-R6`), `decision_closure_register.md`, and `90_decomposition_and_recomposition_blueprint.md`. | Locks `woland_protocol` (opaque envelopes, single-variant `AuthorityEffect::None`), `woland_core`, `woland_cli`/`daemon`/`mcp` (zero math/QM/homology deps), 5-seat blind protocol (`Construct`, `Discriminate`, `Check`, `Critique`, `Integrate`), 7-stage check perimeter, split `HttpPort` + `AnthropicToolRoundPort` + `OPP-03` 3-state ledger (`PreflightRefused` / `DispatchedInFlight` / `Settled`), `W-02` SHA-256 canonicalization (`omega-canonical-v1` + `rfc8785-jcs`) & `CanonicalTerm` vs `DisplayOnly` float firewall, and dead `BoundaryRecord<8hex>` elimination. *Closes/scopes: `WCB-01..08`, `OPP-03`, `W-02`, `WOL-DEC-02`.* |
| **`woland_retinue_v02_outline.md`** | **Symbol Game (PFP) & Typed Host Runtime (`RuntimeRequestV2`):** Compresses `design/{01,p0,p1}` and `woland_v0001/{01,02,04,05,07,08}*.md`, `pfp_symbol_game\`. | Binds `woland.exe` to Symbol Game: `RuntimeRequestV2` / `RuntimeOutcomeV2` / `RuntimeRefusalV1`, build-generated per-action `--mcp` JSON Schemas (retiring `woland_support` multiplexing), `SYM SYS` / `mss-boundary-v1` / `PromptShapeShelf` / `CompactContextV1` $L_1$-sparse wire, `PreparedTaskTurn` blinding, 11-stage / 20-mode / 22+3+10-gate pipeline, `omega_retinue_specs` vs snapshot cadence (`WOL-DEC-01`, never editing `omega_contracts/build.rs`), `WF54` 5-seam hooks, two-pass mistake mining, `HostOnly` execution, and parity plan for `WF19`/`WF41`/`WF51`. *Targets: `WOL-DEC-01`, `OR-01`..`OR-04`, `OP-DEC-04`, `pfp_data_types.yaml` `8->11` drift.* |
| **`woland_retinue_v03_outline.md`** | **Exact 3-Stratum Operads & Bounded Workflow Reuse:** Compresses `design/{02,p2}`, `06_rust_crates_math_operads_immune_pciv.md`, `operads\`, reconciled against live `code\rust\omega_engine\moscow\operads`. | Connects Stratum 1 ($\mathcal{C}_{10}$ via `OperadColour::try_admit` refusing `UndeclaredSort` + 8-letter `DdcOp` refusing motif `CP`), Stratum 2 (`omega_operad_theory` 5-tier + structural `is_identity` + `AgentCapabilitySlice` binding + workflow quotient $A \circ A = A$), and Stratum 3 (`PromptColour` / `OperadTree` / `NullTree` ideals / `Promoted`-only injection unified at `400` per-operand / `1200` total tokens + exact rational `skill_garden` gating + `pfp_operads` owning `ImmuneScreenPort` with zero EIS crate dep). *Targets: `OBS-03`, `OBS-04`, `OBS-06`, `OBS-10`, `OP-DEC-01`..`06`, `OR-05`, `OR-06`.* |
| **`woland_retinue_v04_outline.md`** | **Unified Epistemic Immune System (EIS) & Prompt Civilization (PCiv) Mistake Loop:** Compresses `design/{03,p3}`, `06`, `08`, `eis\`, and `pciv\`. | Collapses 4 immune engines onto `omega_epistemic_immune_system` + `pfp_immune` behind `ImmuneScreenPort` (retiring legacy Signal-2-alone `DEFENSIVE_LOCKDOWN`, `families/immune.rs`, dead `_exact` flag): `ThymusGate` (`256`-char self-panel), strict 4-conjunct `TwoSignalDangerGate` (`TWO_SIGNAL_COLLAPSE`), exact `BigRational` Hill (`1..=16`), 129-bit `BigUint` `TregSupervisor` FDP ($\le 1/10$, plus explicit `TN` telemetry before FPR), `EPIC-OE-PHARMACY-001`. Connects PCiv (`PromptGenomeV1`, `ProtectedSpanV1`, two-graph lineage, $(1/2)^d$ Lamarckian loop $1 \le d \le 10$, Pareto + exact `17/20` PageRank + parameterized `60/30/10`/`60/25/15` reserves + `omega_prompt_workbench` exact GF(2)). *Targets: `OBS-07`, `OBS-11`, `CHAL-12`, `EIS-DEC-01..06`, `PCIV-DEC-01..05`, `OR-08`, `OR-09`.* |
| **`woland_retinue_v05_outline.md`** | **WDP / DDC $C^0 \to C^k$ Cohomology, LGGR & Optional QM / MUB / Majorana Adapters:** Compresses `design/{04,p4,p5}`, `0_woland_retinue_solver.md`, `woland_swarm` 4-move witness tower, `06`. | Connects optional feature-gated adapters (`woland_adapter_math`, `woland_adapter_qm`, `woland_adapter_holonomy`) keeping default `woland.exe` zero-math: WIR -> Repair -> Structure 3-phase protocol, `BigRational` `DdcTapeParser` & `DdcTapeEvaluator` (fixing `Rational64` & `OearsV1` `M`-vs-`T` conflict), `EpisodeSegmenter` ($\Gamma_2 > 0$ never `Resolved`), `MoveNetwork` ($\le 8$), `mine_ddc_ngrams` ($n \le 6$), finite $C^k$ homology/holonomy/sheaf/LGGR (`adequacy.rs` checked by running), `PrimeDescentCoordinator` -> `Prime 002`, and exact QM/MUB/Majorana substrates (`omega_quantum_physics`, `omega_mub`, `omega_majorana`, `omega_wdp`). *Targets: `OBS-04` (`OearsV1`), `OBS-11` (`Rational64`), `OR-10`, `WSC-11`.* |
| **`woland_retinue_v06_outline.md`** *(extension)* | **OEOS Sandbox, Replay Custody & Zero-Socket Context Verification (`docs\`, `government\`):** Compresses `03`, `05`, `06` OS crates. | `omega_sandbox` Windows Restricted Token/AppContainer/ACL/network audit (`W-05`, POSIX fail-closed), `omega_context_verify` (`env_clear()`, zero `reqwest`), `omega_replay` (`T3Verifier`), `omega_intelligence`, `TaskEnvelopeV1` / `NATIVE_BINARY_CHANGED` reconciliation (`OS-DEC-01`, `OS-DEC-02`). |
| **`woland_retinue_v07_outline.md`** *(extension)* | **Multi-Stack Scheduler & Intergate Hysteresis (`RQ-WOL-04`, `02`, `03`, `design/05`):** | Resolves or formally separates `WF_RESEARCH_PFP` (7-act/8-packet), `OEARS` (7-stage), and `Teamwork` (22-seat) under `DeterministicScheduler` (`max_parallelism == 1`), native `check_surprise_kl` `[3/20, 7/2]`, flow band `[4/5, 6/5]`, and `PFP-IG-01..10`. |
| **`woland_retinue_v08_outline.md`** *(extension)* | **Cognitive Operations, Adversarial Defense & Claim-Hygiene Shield (`cogops\`, Blackrod):** | Closes `PFP-IG-09` dangling defense UIDs (`COG-DEC-02`), keeps `cog_ops` Tier 2 until measured delta over `direct_with_public_checks` exists (`COG-DEC-01`), wires anti-sycophancy, prompt-injection segregation, and Claim-Hygiene checks. |
| **`woland_retinue_v09_outline.md`** *(extension)* | **Lean `v4.33.0` Verification, PricedObservation & Cross-Task Transfer (`W-04`, `OR-07`):** | Connects `lean_verify.rs` (`MANDATORY_FORBIDDEN_CONSTRUCTS`), Bellman/adaptive observation scheduling (`PricedObservation`), empty-pool structure growth (`TheAleph` / `GenesisDiscoveries`), and structural (non-lexical) witness reuse across tasks (`WSC-11`, `OR-07`). |
| **`woland_retinue_v10_outline.md`** *(extension)* | **Closed-Loop Autopoietic Woland Under Bounded Human Sovereignty (`DX1` & Stop Conditions):** | Integrates the full autopoietic loop (obstruction witness -> `CANDIDATE` antibody -> Thymus self-panel negative selection -> PCiv Lamarckian edit -> Operad quotient cache -> `HostOnly` regression suite -> offline `HumanAdmissionApplierV1` review packet), preserving `DX1` external signing-key custody and sharp stop conditions. |

### Mandatory 8-Section Structure Inside EVERY Outline (`v01`..`v10`)
1. **Header & `Terms` Block** (`AuthorityEffect: None`, `authorized_by: None`, `GenesisEffect: None`, `holds_on`, `supplies_terms`, exact source docs absorbed).
2. **Delta Architecture** (strictly incremental over `v(k-1)` — do not repeat prior boilerplate).
3. **Closed Vocabularies, Exact Arithmetic & Open Residual Ledger** (explicitly tagged `[EXISTING_OBSERVED]`, `[PROPOSED_DESIGN]`, `[OPEN_RESIDUAL]`, `[MISSING_SOURCE_SYMBOL]`).
4. **Source Compression Traceability Table** (exact source files/sections absorbed by this version).
5. **Runnable Demo Acceptance Criterion** (exact `woland.exe` command, expected stdout, generated artifact path, and verification that default `woland.exe` pulls zero math crates).
6. **Full Prize-Target Test Plan** (Section 3 below).
7. **One-File-at-a-Time Rust Authorship Queue for This Version's Wave** (new files under `src\rust\omega_engine\` are written one file at a time; `code\rust\anomalon\omega_engine\crates_rs\` is read-only prior art, not a move source; Section 5 below).
8. **4-Point Claim Hygiene Summary**.

---

## 3. Phase 3 — Full Falsifiable Test Plans on the Four First Big Prize Targets

Across `v01` (revised) through `v05`, **all four big prize targets** below MUST receive concrete, executable test plans (additional versions `v06`–`v10` deepen or combine them). Use exact disk paths only:

1. **Prize Target 1 — MUB(6) (`atlas\papers\006_quantum_mechanics_and_gravity\006_mub`):**
   - Key anchors: `paper.md`, `derivations_dag.json`, `mub_derivations_dag.json`, `paper_claim_ledger.md`, `code\Cargo.toml`, `code\python\check_parity.py`, `lean4\`, `evidence\`, `quantitative-gap\`.
   - Target swarm tasks: verify coordinate projection vs multiplicity vs cell-enclosure receipts, audit open obligations without over-claiming, replay `omega_mub` / Python parity under `AuthorityEffect: None`.
2. **Prize Target 2 — Majorana (`atlas\papers\006_quantum_mechanics_and_gravity\005_majorana`):**
   - Key anchors: `the_majorana_problem.md`, `microsoft_majorana_problem.md`, `finite_readout_program.md`, `majorana_research_dag.json`, `claim_ledger.yaml`, `code\cech_gate.py`, `code\braid_action.py`, `lean4\`.
   - Target swarm tasks: finite readout obstruction checks, Čech / braiding gate replay, DAG-to-claim-ledger closure audit via optional `omega_majorana` adapter.
3. **Prize Target 3 — Theory of Finite Quantum Mechanics (`atlas\papers\006_quantum_mechanics_and_gravity\010_theory_of_finite_quantum_mechanics`):**
   - Key anchors: `paper.md`, `paper_math_spine.json`, `paper_claim_ledger.md`, `verify_deposit.py`, `SHA256SUMS`, `code\tests\`, `lean4\`.
   - Target swarm tasks: `verify_deposit.py` / `SHA256SUMS` custody integrity verification, exact rational/cyclotomic finite-QM control checks via optional `omega_quantum_physics` adapter, claim-to-Lean spine audit.
4. **Prize Target 4 — Master Derivation DAG (`dag\derivation_dag.json`, `16.93 MB`):**
   - Key anchors: canonical `DER`/`OWE` nodes, `OWED` vs `DERIVED` cone closure, `holds_on` / `supplies_terms` edge checks, countermodel attachment.
   - Target swarm tasks: 5-seat blind audit of selected open `OWED` obligation cones, DDC `C^0 -> C^1` gluing across multi-step derivations, EIS `CANDIDATE` antibody capture from intentionally poisoned test nodes.

### Mandatory Elements in Every Outline's Prize Test Plan
- **Exact Scope & Pinned Inputs:** Exact file paths, node/claim IDs, and `git_rev`.
- **Deterministic Offline Commands:** Exact `cargo test --offline ...`, `cargo clippy --offline ...`, `cargo tree ...`, `py -3.12 -m pytest ... --basetemp=...`, `lake build ...` (strict `-DwarningAsError=true` where Lean applies).
- **Cost & Provider Envelope:** `$0` (`HostOnly` offline) default; whenever a live LLM seat smoke test is included, specify exact `:free` or micro-USD cap, `OPP-03` 3-state assertions (`PreflightRefused` = `0` spend, `DispatchedInFlight` holds reservation on timeout without auto-refund, `Settled`), and zero hardcoded secrets.
- **Positive Controls (Must Pass Green):** Concrete invariants checked on output values/digests (never `assert True` or tautological pass).
- **Hostile / Mutation Falsifiers (At Least `3` per Outline — Must Fail Red):** Concrete negative tests demonstrating each gate actually catches faults (e.g., Signal-2-only danger must NOT trigger `DEFENSIVE_LOCKDOWN`; undeclared colour fails `OperadColour::try_admit` with `UndeclaredSort`; motif `CP` rejected by DDC parser; `f64` inside canonical struct rejected with `CANONICAL_FLOAT_REFUSED`; unverified `ACCEPTED` or tampered `SHA256SUMS` refused; `cargo tree -p woland_cli --offline --edges no-dev` contains `0` math/QM crates; poisoned `OWED` promotion attempt emits `authorized_by: null`).
- **Machine-Readable `Receipt` Contract:** Exact output path (`experiments\anomalon\...` test temp or caller-selected `--receipt-out` path — never write disposable test outputs into tracked historical manifests) and required JSON keys (`status`, `command`, `git_rev`, `input_sha256`, `authority_effect: "None"`, `authorized_by: null`).

---

## 4. Phase 4 — Gated Compression, Condensation & Deletion Sign-Off Protocol

1. **Stage A (Pre-Sign-Off — ZERO Deletions Allowed):**
   - Deliver `WOLAND_COMPRESSION_INVENTORY.tsv`, `woland_retinue_v01_outline.md` (revised) through `v05_outline.md` (and any `v06`–`v10`), plus `experiments\anomalon\omega_engine_moscow\DELETION_SIGN_OFF_PACKET.md` (`AuthorityEffect: None`).
   - Run an automated audit confirming:
     - `100%` of files in `woland_v0001\`, `woland_v0000\woland_swarm\`, and sibling Moscow subdirs appear in `WOLAND_COMPRESSION_INVENTORY.tsv`.
     - Zero dropped `OPEN_RESIDUAL` items (`OBS-03/04/06/07/10/11`, `CHAL-12`, `WOL-DEC-01`, `RQ-WOL-04`, `DX1`, `W-04`, `OP-DEC-04`, `COG-DEC-02`, `OS-DEC-01/02`, `OR-01..10`) and zero dropped negative controls (`WF52`, `WF53`, `R2`–`R4`, `14.30x`).
     - Zero Claim Hygiene banned words, zero banned `Terms` substitutes, and zero broken relative Markdown links.
2. **Stage B (Executed ONLY After Explicit Reviewer Sign-Off):**
   - Once `DELETION_SIGN_OFF_PACKET.md` and the revised outlines receive explicit approval, delete ONLY the signed-off `ABSORBED_PENDING_SIGNOFF_DELETE` and `DUPLICATE_PENDING_SIGNOFF_DELETE` files, preserve all `PRESERVE_FROZEN_ARCHIVE` paths untouched, and re-run the link and inventory checks.

---

## 5. Phase 5 — Strict One-File-at-a-Time Rust Authorship under `src\rust\omega_engine\`

**HARD RULE: ONE FILE AT A TIME. NO BULK MOVES. NO FOLDER COPIES.**

The crates are built again from the beginning into `src\rust\omega_engine`. New files under `src\rust\omega_engine\` are written one file at a time. **Forbidden:** folder `mv`, `cp -r`, wholesale crate copying, or writing multiple uncompiled files together. Each new file is audited (float firewall, `BoundaryRecord<8hex>` stripping, offline compile/lint/test) and logged in `src\rust\omega_engine\MIGRATION_LEDGER.tsv` before the next file starts. Do not copy the stale pinned derivation JSON. `code\rust\anomalon\omega_engine\crates_rs\` stays read-only prior art until a later human sign-off. It is not a move source.

Before writing the second file, lock the **`src\rust\omega_engine\` Workspace Charter** in `v01` (revised):
- The workspace charter is `src\rust\omega_engine\Cargo.toml` and how it relates to `code\rust\Cargo.toml` (explicit `members`, `[profile.dev]` overflow/opt settings, offline Cargo lockfile/cache usage, zero conflict with existing `code\rust\omega_engine\moscow\operads`, and no duplicate live `omega_moscow_operads` member). Keep `code\rust\anomalon\omega_engine\crates_rs\` untouched as read-only prior art until a later human sign-off. It is not a move source.
- **Explicit Exclusion Rule:** Do **NOT** copy the stale pinned derivation JSON (`8.15 MB` `omega_woland\src\pinned_derivation_dag_17dab78b.json`), and strip all dead generated `BoundaryRecord<8hex>` / `BoundaryError<8hex>` / `l4_boundary_tests_<8hex>` boilerplate (`0` cross-file callers across `84` structs in `omega_woland\src\`) on every newly written file, collapsing real semantic bounds onto a single shared `BoundedAdmitter<T, const CAP: usize>` (`WCB-05`).

### Wave Order & Concrete Wave `v01` File-by-File Seed Queue
Author new files bottom-up along the acyclic dependency DAG aligned with `v01`..`v05`. Cite prior-art files only as read-only citations, not as files to move:
- **Wave `v01` (Zero-Math `woland.exe` Kernel — First `10` atomic single-file writes under `src\rust\omega_engine\`):**
  1. `src\rust\omega_engine\Cargo.toml` (workspace skeleton with zero math/QM crates)
  2. `src\rust\omega_engine\crates\woland_protocol\Cargo.toml`
  3. `src\rust\omega_engine\crates\woland_protocol\src\lib.rs` (`AuthorityEffect::None`, `OpaquePayload`, `OpaqueReceipt`, `ProtocolRefusal`, `ToolDescriptor`, `HttpPort` trait — strictly zero math/domain deps)
  4. `src\rust\omega_engine\crates\woland_core\src\exact.rs` (read-only prior art: `code\rust\anomalon\omega_engine\crates_rs\` ... `omega_woland\src\exact.rs`; not a file to move)
  5. `src\rust\omega_engine\crates\woland_core\src\jcs.rs` (unified `W-02` SHA-256 canonicalizer + `CanonicalTerm` float firewall, reconciled with live `code\rust\core\types\jcs.rs`; read-only prior art: `code\rust\anomalon\omega_engine\crates_rs\` ... `omega_woland\src\jcs.rs` and `wire_json.rs`; not files to move)
  6. `src\rust\omega_engine\crates\woland_core\src\providers\credentials.rs` (read-only prior art: `code\rust\anomalon\omega_engine\crates_rs\` ... `omega_woland\src\providers\credentials.rs`; not a file to move)
  7. `src\rust\omega_engine\crates\woland_core\src\providers\request.rs` (read-only prior art: `code\rust\anomalon\omega_engine\crates_rs\` ... `omega_woland\src\providers\request.rs`; not a file to move)
  8. `src\rust\omega_engine\crates\woland_core\src\providers\budget.rs` (enforcing `OPP-03` 3-state ledger `PreflightRefused` / `DispatchedInFlight` / `Settled`; read-only prior art: `code\rust\anomalon\omega_engine\crates_rs\` ... `omega_woland\src\providers\budget.rs`; not a file to move)
  9. `src\rust\omega_engine\crates\woland_core\src\providers\transport.rs` & `direct.rs` (one file at a time, adding `NvidiaNim` & `FuguUltraV2` preflight param guards; read-only prior art: `code\rust\anomalon\omega_engine\crates_rs\`; not files to move)
  10. `src\rust\omega_engine\crates\woland_cli\src\main.rs` (newly written thin binary `woland.exe` passing `cargo tree -p woland_cli --offline --edges no-dev` with `0` math/QM crates and executing the first runnable smoke demo (`woland check-protocol` / `--version` / offline dry-run receipt))
- **Waves `v02`–`v05` (Next Ordered Single-File Queues in Each Outline):**
  - **Wave `v02` (`symbol_game_runtime`, `symbol_game_host`):** Reconcile each newly written file line-by-line against live `code\rust\runtime\symbol_host_runtime\` so newer World B fixes are preserved. Read-only prior art: `code\rust\anomalon\omega_engine\crates_rs\`; not a move source.
  - **Wave `v03` (`operad_canon`, `operad_theory`, `operads`, `pfp_operads`):** Reconcile against live `code\rust\protocol\{operad_canon,operads,pfp_operads}`, `code\rust\math\operad_theory`, and `code\rust\omega_engine\moscow\operads`; apply `OBS-03`, `OBS-04`, `OBS-06`, `OBS-10` fixes when each new file is written. Do not register a second live `omega_moscow_operads` member. Read-only prior art: `code\rust\anomalon\omega_engine\crates_rs\`; not a move source.
  - **Wave `v04` (`epistemic_immune_system`, `pfp_immune`, `prompt_civilization`, `prompt_workbench`):** Reconcile against live `code\rust\protocol\{epistemic_immune_system,pfp_immune,prompt_civilization}`; apply `OBS-07`, `OBS-11`, `CHAL-12` fixes when each new file is written. Read-only prior art: `code\rust\anomalon\omega_engine\crates_rs\`; not a move source.
  - **Wave `v05` (Feature-Gated `woland_adapter_{math,qm,holonomy}` + `wdp`, `lggr`, `homology`, `holonomy`, `sheaf_theory`, `solvers`, `quantum_physics`, `mub`, `majorana`):** Keep behind Cargo features; never link into default `woland.exe`. Read-only prior art: `code\rust\anomalon\omega_engine\crates_rs\`; not a move source.

### Mandatory 5-Step Atomic Gate Per Single File
For **every** single new file written under `src\rust\omega_engine\`:
1. **Read-Only Prior-Art Check:** Read `code\rust\anomalon\omega_engine\crates_rs\...` and any live counterpart in `code\rust\...` as read-only citations (preserve all newer live fixes). Do not move or copy those files.
2. **Clean-Room Single-File Write:** Strip `BoundaryRecord<8hex>` bloat, apply `W-02` float firewall and targeted `OBS-*` fix, preserve docstrings/comments cleanly. (If a sibling type is temporarily needed for compilation of that 1 file, define the minimal trait/stub cleanly in `woland_protocol` rather than copying another file early.) Do not copy the stale pinned derivation JSON.
3. **Immediate Scoped Verification:** Run `cargo check --offline`, `cargo test --offline -p <crate>`, `cargo clippy --offline -p <crate> -- -D clippy::float_cmp -D clippy::float_arithmetic`, plus `cargo tree -p woland_cli --offline --edges no-dev` whenever touching `woland_protocol`/`woland_core`/`woland_cli`.
4. **Ledger Entry:** Append 1 row to `src\rust\omega_engine\MIGRATION_LEDGER.tsv` before the next file starts. `source_path` records a read-only prior-art citation, not a file to move:
   `seq | source_path | source_sha256 | target_path | target_sha256 | world_b_counterpart | repairs_applied | test_command | exit_code | status`
5. **No Premature Delete:** Do NOT delete any source file until explicit review sign-off. Keep `code\rust\anomalon\omega_engine\crates_rs\` intact as read-only prior art; writing a new file under `src\rust\omega_engine\` does not move or retire it.

---

## 6. Execution Order & Deliverable Checkpoints

Execute in strict sequence and pause cleanly at Gate A before deleting anything:
1. Run `git rev-parse HEAD`, `git status --short`, and active-build check (`Get-Process cargo,rustc,lake,lean`).
2. Read all sources listed in Section 1 and generate `experiments\anomalon\omega_engine_moscow\WOLAND_COMPRESSION_INVENTORY.tsv` (+ summary `.md`).
3. Write `woland_retinue_v01_outline.md` (revised) through `woland_retinue_v05_outline.md` (and `v06`–`v10` only where each meets the delta + demo + prize test-plan bar).
4. Write `experiments\anomalon\omega_engine_moscow\DELETION_SIGN_OFF_PACKET.md` (`AuthorityEffect: None`) and run automated coverage/residual/link/hygiene verification (**0 deletions executed**).
5. Write ONLY **File #1–#3** (`src\rust\omega_engine\Cargo.toml`, `src\rust\omega_engine\crates\woland_protocol\Cargo.toml`, `src\rust\omega_engine\crates\woland_protocol\src\lib.rs`) under `src\rust\omega_engine\`, one file at a time. **Forbidden:** folder `mv`, `cp -r`, wholesale crate copying, or writing multiple uncompiled files together. Each new file is audited (float firewall, `BoundaryRecord<8hex>` stripping, offline compile/lint/test) and logged in `src\rust\omega_engine\MIGRATION_LEDGER.tsv` before the next file starts. Do not copy the stale pinned derivation JSON. Treat Files #1–#3 as a minimal compiling + tested offline Cargo proof-of-life (`cargo test --offline` + `cargo clippy --offline` + `cargo tree` verified), then stop and present all outlines, the deletion packet, and the live `src\rust\omega_engine\` pilot receipt for review sign-off.
```

---

## PART II — Second-Opinion Review Scorecard (Pass This Prompt + Part I to an Independent Reviewer Model)

Copy and send the block below together with Part I to a second model (e.g., Claude, GPT, Gemini, or Nemotron) before launching Grok:

```markdown
You are an adversarial Principal Systems Architect auditing a prompt (Part I above) before it is dispatched to Grok to build `woland.exe` and compress `experiments\anomalon\omega_engine_moscow\`. Evaluate Part I on the 10 failure modes below. Cite exact fixes (not vague praise). Preserve `AuthorityEffect: None`, Claim Hygiene, and `Terms`.

1. **Time-to-First-Working-Binary Risk:** Does Part I deliver a runnable `woland.exe` fast enough, or could Grok stall in endless design-doc writing before proving Cargo compiles in this Windows offline environment? Propose any tightenings to Checkpoint 5 (or moving a minimal `woland_cli` binary earlier).
2. **Cargo Workspace & Offline Vendor Risk (`src\rust\omega_engine\` vs `code\rust\Cargo.toml`):** Are offline crate paths (`code\rust\...`), `Cargo.lock`, and vendored crates-io dependencies (`num-bigint`, `num-rational`, `reqwest`, `serde_json` `arbitrary_precision`) specified unambiguously so `cargo test --offline` will not fail on missing registry caches or duplicate workspace member conflicts (`code\rust\omega_engine\moscow\operads`)?
3. **World B vs World C Overwrite Trap:** Is the reconciliation fence against live `code\rust\protocol\{pfp_operads,prompt_civilization,epistemic_immune_system,pfp_immune}` and `code\rust\runtime\symbol_host_runtime` strong enough so Grok never overwrites newer `omega_codex_1` repairs with older `code\rust\anomalon\omega_engine\crates_rs\` code?
4. **One-File-at-a-Time Viability:** In Rust, porting 1 file (`mod providers;` / cross-module imports) often hits missing sibling modules until dependencies land. Does Part I's atomic per-file gate handle dependency ordering and minimal `woland_protocol` trait boundaries cleanly without encouraging disguised bulk copies?
5. **Prize-Target Test Plan Falsifiability:** Are the test plans on `006_mub`, `005_majorana`, `010_theory_of_finite_quantum_mechanics`, and `dag\derivation_dag.json` genuinely falsifiable (executable inputs, non-tautological assertions, real hostile mutations that actually run against `woland.exe` / Python / Rust harnesses), or could Grok satisfy them with toy mock checks?
6. **`OPP-03` Ledger & API Safety:** For any live-provider seat test in `v02`–`v10`, are `0` micro-USD / `:free` guards, timeout `OutcomeUnknown` hold rules, and memory-only credential hygiene airtight?
7. **Open Residual Coverage:** Check whether all `15` tracked open items from `decision_closure_register.md` & `P5_CROSS_PILLAR_SEAM_GLUING.md` (`OBS-03`, `OBS-04`, `OBS-06`, `OBS-07`, `OBS-10`, `OBS-11`, `CHAL-12`, `WOL-DEC-01`, `RQ-WOL-04`, `DX1`, `W-04`, `OP-DEC-04`, `COG-DEC-02`, `OS-DEC-01`, `OS-DEC-02`) are explicitly assigned to an outline and test plan.
8. **Autopoietic Realism vs. Hype:** Does the `v01`–`v10` progression specify an engineering loop where mistakes genuinely update EIS/PCiv/Operad artifacts under host checks without smuggling self-certification or overclaiming?
9. **Deletion Safety:** Is Stage A -> human sign-off -> Stage B deletion discipline airtight against accidental loss of provenance, manifests, or negative empirical controls (`WF52`, `WF53`, `R2`–`R4`, `14.30x`)?
10. **Context Budget & Truncation Defense for Grok:** Inspect whether asking Grok to read `~2,500+` files across `omega_engine_moscow\` and emit up to `10` outlines in one session risks shallow summaries or context overflow. Recommend explicit batching/sub-step check-ins if needed.

Return:
- `CRITICAL_GAPS` (must fix in Part I before sending to Grok),
- `IMPROVEMENTS` (concrete wording/order patches),
- `KEEP_AS_IS` (verified sound constraints), and
- `GO_OR_REVISE` verdict (`AuthorityEffect: None`).
```

---

## Claim Hygiene Summary

1. **What this artifact supports:** A disk-verified, two-part prompt specification (`Part I` for Grok on `C:\Users\a343o\source\repos\omega_codex_1` branch `chore/anomalon-moscow-woland-cleanup`, plus `Part II` independent review scorecard) referencing exact paths, crate rosters, open residuals, four prize targets (`006_mub`, `005_majorana`, `010_theory_of_finite_quantum_mechanics`, `dag\derivation_dag.json`), gated compression rules, and a sequential one-file-at-a-time Rust authorship protocol under `src\rust\omega_engine\`.
2. **What this artifact does not support:** Execution of Grok's review, compilation of `code\rust\anomalon\omega_engine\crates_rs\`, closure of any `OPEN` residual, or deletion of any Moscow source document. This prompt file does not itself create the new crate tree.
3. **Narrowest defensible claim:** Under the inspected checkout state (`omega_codex_1@9ddf0faee4`), all referenced input directories, baseline docs, live World B crate directories, and prize-target directories exist at the paths stated (correcting `007_majorana` to `005_majorana`), and every edit/deletion step in the prompt is gated behind explicit verification receipts and human review sign-off.
4. **Next test needed:** Run Part II against an independent reviewer model, apply any `CRITICAL_GAPS` patches to Part I, then dispatch Part I to Grok in `C:\Users\a343o\source\repos\omega_codex_1`.
