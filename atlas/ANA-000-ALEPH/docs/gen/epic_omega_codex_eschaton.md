# EPIC: Omega Codex Eschaton — Genesis-to-Cosmos Piecemeal Reconstruction, Education & DAG Campaign

**AuthorityEffect:** None.  
**Status:** Active Planning & Coordination Charter (Edition 1.0 — November 27, 2026)  
**Pinned Genesis Source:** [`dbccpage/19L57G1`](https://github.com/dbccpage/19L57G1) @ `f7bc4af97ed616c9f03c791dc038ae65146bd9ff` (read-only)  
**Maintained Formal Destination:** `fm/lean/OmegaCodexEschaton/` (`../../../../fm/lean/OmegaCodexEschaton/README.md`, historical path, not in current tree) (`leanprover/lean4:v4.33.0`, core Lean only, zero Mathlib, zero `sorry`)  
**Maintained Educational Destination:** `education/004_u1_genesis/primitives/omega_codex_eschaton/` (`primitives__omega_codex_eschaton__README.md`, historical path, not in current tree)  
**Canonical DAG & Derivation Owners:** `dag/` and `omega_engine_applications/omega_codex_apps/codex_search/atlas/`  
**Planning Horizon:** 14-day target (~250 small, reviewable PR slices; measured by reviewed source dispositions, proved correspondences, paired lessons, and explicit open/discharged obligations—never artificial PR padding).

---

## 1. Five-Member Team Operating Agreement (Who Does What)

To prevent duplicate trees, unreviewed prose drift, or git collisions across `omega_codex`, each participant operates within an explicit lane:

| Team Member | Role Title | Primary Responsibilities & Authority | Explicit Non-Actions (Anti-Mess Fences) |
|---|---|---|---|
| **Jeremy** | **Principal Author & Human Arbiter** | Sets mathematical and philosophical questions; resolves genuine design forks (e.g., which terms belong to distinction vs. quotient continuation); supplies offline historical archives; authorizes scope changes; holds **sole merge authority** (`human-promotion-firewall`). | Never bypassed on merges or open-obligation closures. |
| **ChatGPT** | **"Grumpy Old Professor" — Architectural & Pedantic Referee** | Audits every slice PR for unstated premises, missing quantifiers, prose that outruns Lean definitions, silent closure of open DAG gaps (`tfq_0332`, `tfq_0355`), and pedagogical clarity; sets explicit checkpoint acceptance questions. | Does not accept green CI or model consensus in place of a checked proof or countermodel. |
| **Codex** | **Primary Reconstruction, Lesson & DAG Workhorse** | Executes the bulk of the ~250 small PR slices: maintains the single canonical Coverage Ledger; writes narrow `OmegaCodexEschaton` correspondence/reconstruction modules and Lake checks; writes paired sequential Markdown + synchronized two-column HTML/PDF lessons; updates five-field derivation dossiers, canonical DAG records, and local Atlas snapshots. | Never merges PRs; never rewrites raw historical receipts; never creates competing `Derivation.*` source roots; never launches unattended paid API loops. |
| **Gemini + Jeremy** | **Edge-Case Lab, Difficult Derivations & Multi-Model Coordinator** | Works interactively with Jeremy on subtle edge cases, multi-step countermodels, tricky proof obligations, corpus/PDF tooling, and targeted model dispatches to **Astra** (`gpt-6.2-astra`), **Sol** (`gpt-6.2-sol`), **Nemotron** (`nvidia/nemotron-3-ultra-550b-a55b`), and **Fugu** (`fugu-ultra-v2.0` when quota permits). The root `fugu/` runner directory is removed. | Does not edit files owned by an active Codex PR branch without explicit branch handoff; stages only explicitly named paths. |
| **Grok** | **Independent Deep Researcher & Adversarial Verifier** | Performs independent deep-research checks, external literature/physics verification (e.g., CCC crossover equations, Yamabe/Starobinsky boundary data, conformal weights), and adversarial countermodel searches against proposed bridges and quantifier claims via bounded handoff packets. | Model reviews are recorded as adversarial review evidence—never treated as proof dependencies that discharge a Lean or DAG obligation. |

### Verified Local Model & API Environment Note

The following environment variable names were recorded from the workspace `.env`. The root `fugu/` runner inspected with that note is removed: `OPENAI_API_KEY` (`gpt-6.2-astra`, `gpt-6.2-sol`), `NVIDIA_API_KEY` (`NVIDIA_MODEL_NEMOTRON_3_ULTRA_550B_A55B` and sibling NVIDIA endpoints), `OPENROUTER_API_KEY`, `ANTHROPIC_API_KEY`, `FUGU_API_KEY`, `GROQ_API_KEY`, and `CEREBRAS_API_KEY`. A standalone `XAI_API_KEY` is not presently set in `.env`. Accordingly:
1. Bounded Grok handoff packets prepared by Codex or Gemini are executed either **directly by Jeremy in Grok DeepSearch / Heavy** (raw prompt and response kept with that handoff) or **via Gemini through a verified OpenRouter / xAI route** once Jeremy confirms the exact model identifier. The former archive `_ow/oc_eschaton/prompt_NNNN/` is no longer in the tree.
2. No agent may invent an unverified Grok endpoint or model string.

---

## 2. Anti-Mess Repository & Branch Coordination Rules

1. **One Isolated Branch / Worktree per Active Stream:**
   - Codex works in dedicated feature branches (`feat/eschaton-s<saga>-<slug>`) using an isolated git worktree when another session has uncommitted files in the main checkout.
   - Gemini + Jeremy edge-case sessions use separate `lab/eschaton-<slug>` branches (or explicit commits on a shared PR branch only when Codex is paused awaiting review).
2. **Explicit File Staging Only:**
   - Always run `git add -- <explicit_path_1> <explicit_path_2>`. Never run `git add .` or `git add -A`, and never stage `.vscode/**`, `.lake/**`, `target/**`, or unrelated working-tree experiments (such as `experiments/general_relativity/**`).
3. **Single Heavy Build Lock:**
   - Before invoking `lake` or `cargo`, check active machine processes across worktrees (`lake`, `lean`, `cargo` excluding `--stdin` editor servers). Run at most one heavy build at a time; reuse passing results when source, imports, toolchain, target, and flags match.
4. **Definition of Done for Every Reconstruction Slice (6-Part Unit):**
   - **(i) Source Disposition:** Pinned `19L57G1` declaration(s) + existing `omega_codex` counterpart(s) compared by full signature in the Coverage Ledger (`equality`, `equivalence`, `implication`, `specialization`, `counterexample`, `historical`, or `open_obligation`).
   - **(ii) Lean 4.33.0 Module:** Narrow module under `lean4/OmegaCodexEschaton/` (historical path, retired/not in current tree) (preferring adapters/specializations of maintained `OmegaCodex.*` theorems over duplicate proofs), compiled with zero `sorry` and audited via `#print axioms`.
   - **(iii) Educational Lesson:** Plain English before notation, symbol/type/`holds_on` table, exact Lean mapping, positive example + obstruction/counterexample, stdlib-only Python check, interpretation boundary, and valid GFM Markdown (plus synchronized HTML/PDF via generator when visual guides change).
   - **(iv) Five-Field Derivation Dossier:** `1. Statement`, `2. Holds On (Terms)`, `3. Discharges / Extends`, `4. Counterexamples / Excluded Scope` (`countermodel:` / `obstructs:`), `5. Lean / Rust / Receipt Pointers`.
   - **(v) Canonical DAG & Atlas Update:** Update the applicable claim/evidence/status/typed edges (attaching new evidence to an existing claim without inventing artificial edges when mathematical dependencies are unchanged; keeping Python classroom scripts out of canonical DAG check fields per `migrate_dag_to_rust_checks --check`), preserve open authorization/L1/spine/succession/continuum boundaries (`tfq_0332`, `tfq_0355`, `FiniteToContinuum`), run `build_dag --check` / `validate_derivation_dag`, and refresh the local Atlas export + SQLite DB (`export_vertex_ai_markdown.py`, `omega_memory.py build-db`, `check-card`, `embedding-delta`).
   - **(vi) Review Checkpoint:** Focused review questions for Jeremy and ChatGPT, plus an optional bounded handoff packet for Grok/Gemini when a specific bridge or countermodel question warrants independent scrutiny.

---

## 3. Campaign Scope Census (Baseline Inventory to Reconcile & Review)

Listing an item in an inventory is metadata registration, not content review. Every item below must receive an explicit **content-review disposition** during the campaign:

| Corpus Population | Pinned Source / Path | Baseline Count | Initial Status |
|---|---|---:|---|
| **Frozen Genesis `Derivation/` Umbrella** | `19L57G1` @ `f7bc4af97ed6`: `lean4/Derivation.lean` direct imports | 62 Lean files | Inventoried in `machine_context.json` & `cosmology/source-index.tsv` *(historical path, retired/not in current tree)* |
| **Frozen Genesis Transitive Non-Umbrella** | `19L57G1` @ `f7bc4af97ed6`: `Derivation/LocalStrategy.lean` (via `G1Class`) | 1 Lean file | Inventoried |
| **Frozen Genesis `ParkedAudit` Population** | `19L57G1` @ `f7bc4af97ed6`: `lean4/ParkedAudit.lean` (`Composing`, `DiffAnchor*`, `Form*`, `Iso*`) | 12 Lean files | Inventoried (total `lean4/Derivation/` = **75 Lean files**) *(historical path, retired/not in current tree)* |
| **Frozen Genesis `research/` Tree** | `19L57G1` @ `f7bc4af97ed6`: `research/` | 483 Lean files in 102 Lean-bearing dirs (127 immediate dirs / 2,915 tracked files) | Screened in `cosmology/research-projects.md`; slice-by-slice content disposition required |
| **Maintained `omega_codex` Lean Roots & Libraries** | `ZeroEquivalence.lean`, `PrimitiveDifference.lean`, `MirrorNonIdentification.lean`, `lean4/OmegaCodex/`, `lean4/DerivationSources/` (`RecoveryRegime`), `lean4/WitnessedDifference/`, `lean4/LGGR/`, `lean4/FiniteToContinuum/` | Existing repo estate | Reuse-first mapping required per slice *(historical path, retired/not in current tree)* |
| **Maintained `omega_codex` DAG & Education** | `dag/derivations/01_pregenesis/` .. `08_succession/`, `education/` | Existing repo estate | Read via Atlas packet before each slice; preserve open boundaries (`tfq_0332`, `tfq_0355`) |
| **External Physics & Cosmology Corpus** | The `_ow/penrose/` reading copies are no longer in the tree | 15 tracked files (+ `raw/` capture) were cleaned in Saga 0 | Removed from the tree |
| **Offline Historical Archives** | Jeremy selects material for intake | Outside the current review | S7.4 scope decision (`primitives__omega_codex_eschaton__campaign_audit.md#offline-archive-scope`, historical path, not in current tree) |

---

## 4. Master Saga & Story Roadmap with Assignments

### Saga 0 — Seed Baseline, Replay Reproducibility & Corpus Hygiene (PR #610)
*Goal: Turn PR #610 into a clean, reproducible, zero-drift baseline before launching Codex's ~250-PR campaign.*

| Story ID | Story Deliverable | Primary Owner | Verifier / Support | Referee / Gatekeeper | Status |
|---|---|---|---|---|---|
| **S0.1** | Commit standalone Lean `v4.33.0` sandbox config (`_ow/oc_eschaton/replay/`) + `replay_three_point.py` + `lean_replay_receipt.json`, preserving original `lean_verification_receipt.json`. | Gemini + Jeremy | Lean `v4.33.0` compiler | ChatGPT + Jeremy | **DONE (PR #610)** |
| **S0.2** | Establish canonical runnable packet in `education/004_u1_genesis/primitives/omega_codex_eschaton/` (`lesson_checks.py`, `machine_context.json`, `verification/local_python.json`) and archive pointer from `_ow/oc_eschaton/genesis_reconstruction.md`. | Gemini + Jeremy | Python 3.12 stdlib suite (9 checks) | ChatGPT + Jeremy | **DONE (PR #610)** |
| **S0.3** | Build single-source `generate_handout.py`, replace pipe-table code fences in `projection_quotient_descent.md` with sequential GFM sections, apply all 5 mathematical prose corrections, regenerate `.html`/`.pdf`, and visually inspect all 3 rendered PDF pages. | Gemini + Jeremy | `generate_handout.py --check` + `fitz` PNG inspection | ChatGPT + Jeremy | **DONE (PR #610)** |
| **S0.4** | Clarify CI vs. opt-in build status and targeted review discipline in `lean4/OmegaCodexEschaton/README.md`. | Gemini + Jeremy | Repo link & hygiene check | ChatGPT + Jeremy | **DONE (PR #610)** *(historical path, retired/not in current tree)* |
| **S0.5** | Repair `_ow/penrose/` reading copies via deterministic `.tex` converter (`build_clean_reading_copies.py`), preserve raw Substack scrape under `raw/`, and mark ASR/diarized transcript discrepancies. | Gemini + Jeremy | Grok (follow-up CCC cross-check) | ChatGPT + Jeremy | **DONE (PR #610)** |
| **S0.6** | Complete PR #610 second-review cleanup pass (mechanical Substack extraction, neutral transcript provenance, `handout_receipt.json` + portable GitHub PDF link, replay optional-mode guards + `lean_replay_execution_evidence.json`, and modest census label) and merge PR #610 (`--merge`) as campaign baseline. | Gemini + Jeremy | ChatGPT + CI | Jeremy (sole merge authority) | **DONE / MERGED (PR #610)** |

---

### Saga 1 — Coverage Ledger Initialization, Observer Quotient & Descent Correspondence
*Goal: Connect frozen `DiffInterface` / `ObsDescent` / `Compression` to maintained `ZeroEquivalence` and `OmegaCodex/ReadoutDescent` with zero duplicated proofs, full DAG linkage, and complete classroom packets.* (~20–25 PRs)

| Story ID | Story Deliverable | Primary Owner | Verifier / Support | Referee |
|---|---|---|---|---|
| **S1.1** *(Codex First PR)* | **Coverage Ledger + First Formal Correspondence (`ObsDescentBridge`):** Initialize canonical machine-readable Eschaton Coverage Ledger (reusing `cosmology/source-index.tsv` + pending-offline table). Add `fm/lean/OmegaCodexEschaton/ObsDescentBridge.lean` comparing `DiffInterface.DiffObs` with `OmegaCodex.ZeroEquivalence.Kernel`, specializing `unary_descends_iff` and `unaryFactor_unique` at `DiffInterface.obsSetoid O`, proving equivalence with `ObsDescent.ClassConstant O f`, and referencing `same_zeroRel_different_descent` as control. Register narrow Lake check, update Lesson 001, write five-field derivation dossier, and update canonical DAG/Atlas. | **Codex** | Gemini (optional Sol/Astra check if needed) | ChatGPT + Jeremy |
| **S1.2** | **Quotient vs. Image vs. Section-Supplied Factorization:** Prove and teach the exact signature distinction between quotient elimination (`ZeroEquivalence`), list-image factorization (`Compression.factor_unique_on_image` vs. `factor_not_unique_off_image`), and report-type factorization with a supplied section (`OmegaCodex/ReadoutDescent.lean`), plus reconcile stale `lean4/LGGR/README.md` root-target note. | **Codex** | Gemini + Jeremy (section-free counterexamples) | ChatGPT *(historical path, retired/not in current tree)* |
| **S1.3** | **Binary & Mod-Setoid Descent, Transition Compatibility & Cross-Observer Controls:** Reconstruct/bridge `ObsDescent.descendMod_exists_iff`, `pair_descend_exists_iff`, `view_descends_pair_blocked`, `DeltaConstant` (own zero-classes) vs. `BinaryCongruent (obsSetoid O) O'.delta` (coarse zero-classes), and `collapseAllObs` (`Bool` 2-point minimal obstruction), plus prepare **first bounded Grok adversarial handoff** checking whether any transition-compatibility edge case slips between `StageMaps.zero_pres` (live-restricted) and global quotient action. | **Codex** | **Grok** (adversarial review handoff) + Gemini | ChatGPT |
| **S1.4** | **Target-Relative Compression & Quantifier Discipline (`Compression.lean`):** Reconstruct/bridge `SigEq`, `pQ_exact`, `pQ_coarsest`, `descent_witness` (choice-free list recursion), `absolute_adequacy_iff_injective`, `dup_no_refine`, `postcompose_no_refine`, `descend_iff_factorsOn_all` vs. `fiberConstant_fixed_D_not_classConstant`, `refinement_not_unique`, `refinement_tie`, and `chain_bounded`. | **Codex** | Gemini + Jeremy (quantifier & tie pedagogy) | ChatGPT |

---

S1.2 lesson and proof map (`primitives__omega_codex_eschaton__factor_domains.md`, historical path, not in current tree) compares the quotient, realized image, finite list and section. The S1.3 lesson (`primitives__omega_codex_eschaton__observer_pairs.md`, historical path, not in current tree) tests two questions on one pile and an update on the live subset. Its independent review question (`primitives__omega_codex_eschaton__live_transition_handoff.md`, historical path, not in current tree) gives the pinned stage example. The S1.4 lesson (`primitives__omega_codex_eschaton__relative_compression.md`, historical path, not in current tree) compares two tied refinements and proves the scope of the finite chain bound.

### Maintained reconstruction after S1.1

Jeremy accepted the frozen-to-maintained correspondence in PR #616. For the rest of the campaign, completion of a reconstruction requires a maintained implementation of the selected Genesis primitives in `OmegaCodexEschaton`, the paired lesson, and a source-bound check. Record existing Omega owners and aliases as reuse. Keep frozen imports in separately compiled compatibility modules and check the transitive local sources of the native target.

The native observer (`../../../../lean4/OmegaCodexEschaton/Observation.lean`, historical path, not in current tree) completes the selected unary interface through `kernelObs`. Its compatibility target (`../../../../lean4/OmegaCodexEschaton/ObservationCompat.lean`, historical path, not in current tree) compares it at the frozen universes. Binary descent, transition compatibility and closure remain later work. S1.2 next compares quotient, realized image and a report type with a supplied section.

For archival recovery, pull the declarations the lesson uses, pin their source and test the maintained statements. The PreMssn profile lesson (`primitives__omega_codex_eschaton__genesis_reconstruction.md#what-the-archive-already-proved`, historical path, not in current tree) captures the first such overlap. The historical project also contains image, word-recovery and pointed graph results. The ledger tracks their separate scope. Consider a path-scoped CI receipt replay for changes to the Eschaton modules and their inputs.

The S7.4 DAG maintenance record (`primitives__omega_codex_eschaton__verification__s74_dag_maintenance.json`, historical path, not in current tree) compares all three repository checks before and after repairing the four WDP receipt paths and the DER-52 Rust locators. DER-9704 has a Lean receipt and an open Rust binding. All three checks still exit 1. The builder stops at the legacy Python-to-Rust path mapping, the validator at DER-53, and the migration check at DER-9706.

### Saga 2 — Primitive Difference, First Distinction & Authorization Boundaries
*Goal: Reconstruct and cross-link the foundational distinction, involution/categorical initiality, and report-collision families while protecting open authorization boundaries.* (~25–30 PRs)

| Story ID | Story Deliverable | Primary Owner | Verifier / Support | Referee |
|---|---|---|---|---|
| **S2.1** | **Witnessed Irreflexivity & Non-Equivalence Controls:** Bridge frozen `PrimDiff`, `PrimitiveCore`, and `Apartness` with maintained `fm/lean/PrimitiveDifference.lean` (`irrefl_witness_ne`, `selfdiff_consistent`, `meta_diff_without_assertion`, `D2_S2_collapse_equiv`), teaching explicitly why an irreflexive difference relation need not be the complement of an equivalence relation. | **Codex** | Gemini + Jeremy | ChatGPT |
| **S2.2** | **Pointed Initiality, Involution Two-Cycles & Occurrence Support:** Reconstruct/bridge `PrimitiveCats`, `Bridge`, `Breaking` with Omega's `Beginning`, `EdgeWithoutNodes`, `ExternalWitness`, and `OccurrenceCoverage` (including empty-carrier satisfaction of involution laws, 4-point multiple two-cycles, and 3-cycle odd-parity non-2-colorability). | **Codex** | **Gemini + Jeremy** (symmetry/initiality edge cases) | ChatGPT |
| **S2.3** | **Report Collision, Refusal Frontier & Paper 0 Boundary:** Bridge `Refusal`, `RefusalFrontier`, `Generator`, `SeparationCapacity` with maintained `MirrorNonIdentification.lean` and `04_authorization` (`tfq_0332`), keeping decidability and finite-model terms explicit and preserving `tfq_0332`'s open Paper 0 report-erasure obligation untouched unless separately discharged. | **Codex** | **Grok** (premise & decidability audit) | ChatGPT + Jeremy |

The S2.1 lesson (`primitives__omega_codex_eschaton__primitive_witness.md`, historical path, not in current tree) starts with a self-loop on one card and uses an isolated third card to test when difference can define piles.

The S2.2 lesson (`primitives__omega_codex_eschaton__pointed_occurrence.md`, historical path, not in current tree) compares a pointed arrow, occupied flip orbits and the three-edge coloring obstruction.

The S2.3 lesson (`primitives__omega_codex_eschaton__report_collision.md`, historical path, not in current tree) asks what a silent record can count and which positions a bounded chain report can distinguish.

---

### Saga 3 — Stage Obstruction, Closure, Continuation & Network Fidelity
*Goal: Reconstruct stage-level active obstructions, refinements, map-preserving continuation, and presentation/loop obstructions.* (~25–30 PRs)

| Story ID | Story Deliverable | Primary Owner | Verifier / Support | Referee |
|---|---|---|---|---|
| **S3.1** | **Stage Terms, Three-Gate Obstruction & Refinement Coarsening:** Maintain `Stage`, `ActiveObstruction` (separating `live`, `retained`, `ZeroRel`, `guarded`, and off-diagonal demand `D`), `Refines O' O` (`ZeroRel O' ⊆ ZeroRel O`), and `ObsDescent.coarsenMap` (fine-to-coarse surjection vs. section vs. two-sided inverse). | **Codex** | Gemini + Jeremy | ChatGPT |
| **S3.2** | **Promote `ThreePointMapInvalidation` & `ClosureStep.PreservesMaps`:** Promote the reviewed seed extension into `lean4/OmegaCodexEschaton/` alongside `ClosureSymmetry`, `QuotientRetention`, and `ResidualClosure`, establishing exact relationships with existing sealed closure theorems, registering its narrow CI/Lake check, and recording DAG/derivation updates. | **Codex** (with Gemini/Jeremy seed handoff) | **Grok** (adversarial check on carrier-preserving vs. carrier-extending repairs) | ChatGPT + Jeremy *(historical path, retired/not in current tree)* |
| **S3.3** | **No-Outside Support Projection, Round-Trip Fidelity & Loop Holonomy:** Reconstruct/bridge `NoOutside`, `NoOutsideFidelity`, `PresentationNaturality`, `PresentationRelativity`, `PresentationDescent`, `FidelityClosure`, and `EndogenousFidelityGenerator` with Omega's `NaturalSectionHolonomy` and `ProjectionFactor` (local edge coherence coexisting with nontrivial loop holonomy obstruction). | **Codex** | **Gemini + Jeremy** (holonomy countermodels & visual diagrams) | ChatGPT |

The S3.1 lesson (`primitives__omega_codex_eschaton__stage_refinement.md`, historical path, not in current tree) asks when a coarser report can recover a fine class and which stage pairs count as obstructed.

The S3.2 lesson (`primitives__omega_codex_eschaton__closure_continuation.md`, historical path, not in current tree) tests the old swap after a two-color repair and exhibits a same-carrier repair.

The S3.3 lesson (`primitives__omega_codex_eschaton__network_fidelity.md`, historical path, not in current tree) follows a loop that fixes one ordered pair and moves another.

The S4.1 lesson (`primitives__omega_codex_eschaton__supply_and_demand.md`, historical path, not in current tree) compares two histories on one empty sheet, then follows the returned demand through a two-step budget.

The S4.2 lesson (`primitives__omega_codex_eschaton__response_prices.md`, historical path, not in current tree) compares item-only and arity prices on the two supplied separation tasks.

The S4.3 lesson (`primitives__omega_codex_eschaton__window_capacity.md`, historical path, not in current tree) counts common windows and records the disposition of all twelve parked files.

The S5.1 lesson (`primitives__omega_codex_eschaton__passage_attachment.md`, historical path, not in current tree) counts the separately supplied attachment blocks along a mixed passage trace.

The S5.2 lesson (`primitives__omega_codex_eschaton__boundary_weights.md`, historical path, not in current tree) traces both deletion orders and compares the balanced and least-cost residuals.

The S5.3 lesson (`primitives__omega_codex_eschaton__interpreter_limits.md`, historical path, not in current tree) builds a missing row and compares two total extensions that agree on every code.

The S6.1 lesson (`primitives__omega_codex_eschaton__reading_f_classes.md`, historical path, not in current tree) tests the arity bound behind five Reading F repairs and maps 18 research directories.

The S6.2 lesson (`primitives__omega_codex_eschaton__succession_and_duration.md`, historical path, not in current tree) replays the same ending with different gaps and maps the 35 execution and succession projects.

The S6.3 lesson (`primitives__omega_codex_eschaton__transport_and_obstruction.md`, historical path, not in current tree) compares the outer loop with its two faces and traces the 19 transport, parity and cost projects.

The S6.4 lesson (`primitives__omega_codex_eschaton__observer_visibility.md`, historical path, not in current tree) tests how large a difference a zero report can hide and completes the pinned research inventory.

The S6.5 lesson (`primitives__omega_codex_eschaton__witness_erasure_and_budget.md`, historical path, not in current tree) connects marked triples, second-end erasure and exact unary credit preparation.

The S7.1 lesson (`primitives__omega_codex_eschaton__clock_and_cone.md`, historical path, not in current tree) synchronize three clocks and compare two rules that agree on the null cone.

The S7.2 lesson (`primitives__omega_codex_eschaton__finite_quantum_fixtures.md`, historical path, not in current tree) test a shared assignment on nine rows and compare quadratic and cubic three-path readings.

The S7.3 lesson (`primitives__omega_codex_eschaton__crossover_questions.md`, historical path, not in current tree) compare finite prefixes with global realization and state three typed questions for a cosmological crossover.

The S7.4 lesson (`primitives__omega_codex_eschaton__campaign_audit.md`, historical path, not in current tree) reconciles both source inventories and tests the cost of recovering one finite readout.

---

### Saga 4 — The Little Genesis Machine: Inertia, Challenge 3 Minimality, Counting & Parked Audit
*Goal: Reconstruct the state-replay regime family, Challenge 3 Readings L and F with explicit price terms, and give every `ParkedAudit` file a verified disposition.* (~30–35 PRs)

| Story ID | Story Deliverable | Primary Owner | Verifier / Support | Referee |
|---|---|---|---|---|
| **S4.1** | **Empty Regime, Bare Supply Inertia & Mention:** Reconstruct `Basic`, `Inertia`, `Mention`, `Erasure`, `Ext` alongside research `ignition` and `g015_autonomous_stepping`, separating inert supply histories from scheduled demand-driven runs. | **Codex** | Gemini + Jeremy | ChatGPT |
| **S4.2** | **Challenge 3 Readings L vs. F, Explicit Price Classes & Tie Families:** Reconstruct `Progress`, `Minimality`, `MinimalityF`, `RuleBridge`, `Rounds` (stating task, delta comparison class, and item-only vs. two-component cost measure on every minimum claim; teaching the infinite tie family in Reading L vs. isomorphism uniqueness in Reading F). | **Codex** | **Gemini + Jeremy** (Reading F isomorphism edge cases) + **Grok** | ChatGPT + Jeremy |
| **S4.3** | **Counting, Capacity Bounds & Full 12-File `ParkedAudit` Disposition:** Reconstruct `Quot`, `Counting`, `CountTransport`, `TransitionTransport`, `Pigeonhole`, `CapacityBound`, `ObserverInventory`, and audit all 12 `ParkedAudit` modules (`Composing`, `DiffAnchor*`, `Form*`, `Iso*`) into explicit reuse/counterexample/historical dispositions. | **Codex** | Grok (isomorphism-soundness cross-check) | ChatGPT |

---

### Saga 5 — Passage Gates, Graph Genesis, Trace Algebra & Constitutional Diagonalization
*Goal: Cover the multi-gate passage, cell/trace algebra, cost laws, and finite-interpreter / local-strategy boundaries.* (~30–35 PRs)

| Story ID | Story Deliverable | Primary Owner | Verifier / Support | Referee |
|---|---|---|---|---|
| **S5.1** | **Independent Passage Gates, Attachment & Graph Genesis:** Reconstruct `PrimitiveContact`, `PrimitivePassage`, `ContactBridge`, `ContactKernel`, `StableContent`, `Attachment`, `GraphGenesis`, `Horizon` (proving response replay fixes graph stores unless an attachment step is separately authorized). | **Codex** | Gemini + Jeremy | ChatGPT |
| **S5.2** | **Higher Structure, Boundary Cancellation, Weights & Trace Algebra:** Reconstruct `HigherStructure`, `LadderGeneral`, `RenamingStructure`, `BoundaryCancellation`, `WeightProfile`, `TransitionAlphabet`, `TraceAlgebra` and connect with `OmegaCodex/Core.lean` and `HarmonicResidualL1` (making explicit where integer/rational arithmetic and additive aggregation are supplied as terms). | **Codex** | **Gemini + Jeremy** (cochain/L1 repair examples) | ChatGPT |
| **S5.3** | **Represented Constitution, Interpreter Diagonalization & Local Strategy Limits:** Reconstruct `Represented`, `Completion`, `Constitution`, `ControllerCategory`, `InterpreterBoundary`, `Initiality`, `G1Class`, and `LocalStrategy` (distinguishing legal replay, chosen scheduling, and finite-family diagonal escape). | **Codex** | **Grok** + Gemini (`gpt-6.2-astra` structural check if needed) | ChatGPT + Jeremy |

---

### Saga 6 — Exhaustive `19L57G1/research/` Intake & Witnessed Computation Bridges
*Goal: Give every one of the 102 Lean-bearing research projects (127 directories / 2,915 files) and the 3 computation modules a content-reviewed disposition, DAG link, and educational note where load-bearing.* (~65–80 PRs, running in parallel independent intake slices alongside Sagas 1–5)

| Story ID | Story Deliverable | Primary Owner | Verifier / Support | Referee |
|---|---|---|---|---|
| **S6.1** | **Research Family A — Difference, Presentation & Typed Translation (18 dirs):** Content review & DAG mapping of `admission_sign_shadow`, `diagonal_identity`, `f_class_distinctness`, `g010_primitive_removal`, `g012_typed_translation`, `g014_observer_descent`, `higher_order_diagonalization`, `iso_sound*`, `m104_equality_order`, `primitive_difference_tower`, `reading_f_iso`, `s9_obligations`, `setting_translation`, `side_free`, `symmetry_floor`, `typed_translation`, `uncollapse`. | **Codex** | Grok | ChatGPT |
| **S6.2** | **Research Family B — Demand, Execution, Succession & Duration (35 dirs):** Content review & DAG mapping of `alpha_engine`, `boundary_seed`, `described_replay`, `endogenous_demand`, `g001`, `g011`, `g013`, `g015`, `g018`, `ignition`, `instance_demand`, `interpreter_verdict`, `local_reuse`, `magnification`, `multi_depth`, `native_bridge`, `native_structure`, `reachable`, `record_reading`, `represented_execution`, `second_*` (11 dirs), `self_interpreter`, `standing_commitment`, `target_a_execution`, `unboundedness`. | **Codex** | Gemini + Jeremy (`second_succession` / `second_duration` teaching controls) | ChatGPT |
| **S6.3** | **Research Family C — Transport, Obstruction, Cochain Cost & Parity (19 dirs):** Content review & cross-mapping with `WitnessedDifference` / `LGGR` across `balance_carrier`, `closed_family`, `concurrency`, `conservation_ladder`, `convention_price`, `exchange_coefficients`, `family_embedding`, `fresh_characters`, `m109_obstruction_homology`, `m114_solver_adapter`, `natural_sections` (20 files), `oriented_boundary`, `path_dependent_cost`, `reach_additivity`, `reach_measure`, `redheffer`, `seventh_constructor`, `sign_tower`, `twin_pricing`. | **Codex** | **Gemini + Jeremy** + **Grok** | ChatGPT |
| **S6.4** | **Research Family D — Institutions, Internal Syntax/Algebra & Visibility (15 dirs), 15 Saga 7 research projects and 25 non-Lean dirs:** Content review & disposition of `actor_institution`, `domain_adapters`, `evidence_graph`, `institution_forces`, `internal_syntax_logic`, `limit_and_observer`, `m105_number_tower`, `m108_internal_algebra`, `observer_visibility`, `two_theorems`, `x300`–`x310`, plus source review of the 15 finite physics and limits projects taught in Saga 7, and all 25 remaining immediate `research/` folders without Lean files (completing 127/127 directories and 2,915/2,915 tracked files). | **Codex** | Grok | ChatGPT |
| **S6.5** | **Witnessed Erasure, Occurrence Cost & Unary Budget Lessons (`DER-44977`, `DER-44985`):** Paired two-column lessons and DAG tie-outs for `WitnessedDifferenceErasure.lean` (punctured Fano 6-report vs. 7-report parity boundary), `WitnessedOccurrenceCost.lean` (grammar-dependent second-end erasure & 25 ordinary vs. 5 equivariant sections), and `UnaryWitnessBudget.lean`. | **Gemini + Jeremy** (co-authored with **Codex**) | **Grok** (complexity-premise & quantifier audit) | ChatGPT + Jeremy |

---

### Saga 7 — Clocks, Cones, Finite Quantum Fixtures, Cosmology Questions & Offline Archive Intake
*Goal: Connect operational clock/cone calibrations, finite quantum fixtures, `FiniteToContinuum`, and the Penrose CCC papers without smuggling continuum or Hilbert-lift claims. The repository copies under `_ow/penrose/` are no longer in the tree.* (~25–35 PRs)

| Story ID | Story Deliverable | Primary Owner | Verifier / Support | Referee |
|---|---|---|---|---|
| **S7.1** | **Operational Protocols, Two-Rate Clocks & Null-Cone Calibration:** Reconstruct/teach `p200_operational_protocols`, `p201_relational_spacetime`, `target_b_dynamics` alongside Omega's `ClockComparison` and `ConeIntervalCalibration` (closed-loop offset criterion, scale-2 dilation multiplying reference squared interval by 4, quartic surrogate failing rational boost check). | **Codex** | **Grok** (Lorentz/conformal cone check) | ChatGPT |
| **S7.2** | **Finite Interference, Contextuality, Wigner/Stabilizer Fixtures & Open L1 Gap:** Review and teach `p203`–`p209d` and `qm_bridge` alongside `WitnessedDifference` quantum modules, explicitly preserving `07_l1_emergence/tfq_0355` (open residual-to-weight / Hilbert-lift gap). | **Codex** + **Gemini/Jeremy** | Grok | ChatGPT + Jeremy |
| **S7.3** | **Projective Limits, `FiniteToContinuum` & Formal CCC Crossover Question:** Connect `coherent_process_limits`, `endogenous_continuum`, and `lean4/FiniteToContinuum/` with the CCC papers named in `crossover_questions.md` (Meissner–Penrose 2025, Markwell–Stevens 2023, Tod 2015). The repository copies are no longer in the tree. Formulate exact typed questions on what data a conformal/scale quotient preserves and what initial/scale data Yamabe-type crossover equations add, separating proved finite quotient theorems from open physical bridges. | **Gemini + Jeremy + Codex** | **Grok** (deep physics & Yamabe/crossover audit) | ChatGPT + Jeremy *(historical path, retired/not in current tree)* |
| **S7.4** | **Offline Archive Intake & Campaign Closure Audit:** Ingest offline archives as Jeremy supplies them, transition their `pending_intake` rows to reviewed dispositions, verify 100% ledger coverage, run full DAG/Atlas integrity checks, and present final campaign audit for Jeremy's sign-off. | **Jeremy** (supply) + **Codex** (intake) | **Grok** + **Gemini** | **ChatGPT + Jeremy** |

---

## 5. Summary of Artifact Scope (Claim Hygiene Statement)

1. **What this Epic supports:** A concrete division of labor across Jeremy, ChatGPT, Codex, Gemini, and Grok; explicit git/worktree/build fences preventing repository collisions; and a complete Saga/Story map covering all 75 `19L57G1` `Derivation/` files, all 127 `research/` folders (2,915 files), maintained `omega_codex` modules/DAG areas, and Jeremy’s decision on offline archive scope. The `_ow/penrose/` reading copies are no longer in the tree.
2. **What it does not support:** It does not claim that unreviewed source files are already verified, that the 14-day / ~250-PR schedule overrides proof or review quality, or that any open physical/L1/authorization gap has been closed.
3. **Current formal scope.** The seed, unary observer correspondence, and maintained observer reconstruction have distinct receipts. The ledger records their coverage by declaration.
4. **Review the reconstruction.** The campaign audit (`primitives__omega_codex_eschaton__campaign_audit.md#review-the-slices-in-order`, historical path, not in current tree) links each story to its PR. The source comparison (`primitives__omega_codex_eschaton__campaign_audit.md#which-archived-sources-does-lake-actually-use`, historical path, not in current tree) identifies the files covered by the historical archive and by the registered Lake target.
