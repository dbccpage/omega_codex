# ANA-003-WOLAND: Woland and the Retinue Inside Omega Engine V0

- **Level ID:** `ANA-003` (integrated from `ANA-998-WOLAND-RETINUE`; historical claim IDs `ANA998-*` preserved)
- **Status:** Active research program specification and historical closure record. `W-RUN` stays closed (`w_run_certificate = false`; no archive moves or live waves authorized by offline tests).
- **Consolidated Docs:** [`docs/001_retinue.md`](docs/001_retinue.md) (Retinue & cognitive roles), [`docs/002_operating_calculus.md`](docs/002_operating_calculus.md) (Obstruction geometry, duals, operads, EIS, SG0 lessons), [`docs/003_research_and_implementation_backlog.md`](docs/003_research_and_implementation_backlog.md) (Omega Engine V0 P0–P3 backlog), [`docs/004_source_consolidation_ledger.json`](docs/004_source_consolidation_ledger.json) (92-file source disposition ledger).
- **Canonical Code Owners:** [`src/omega_engine_v0`](../../src/omega_engine_v0/src/lib.rs), [`src/omega_engine_v0_runtime`](../../src/omega_engine_v0_runtime/src/main.rs), [`omega_engine/crates_rs/omega_woland`](../../omega_engine/crates_rs/omega_woland), [`fm/lean/OmegaEngine/Moscow/Woland`](../../fm/lean/OmegaEngine/Moscow/Woland/README.md).
- **AuthorityEffect:** `None` (`certified_implies_authorized: false`).

---

## 1. Woland's Purpose

Woland is the epistemic coordination, adversarial opposition, and obstruction-guided repair architecture for Omega Engine V0. Rather than treating model generation as a single monolithic prompt or an unchecked vote across identical personas, Woland organizes specialized reasoning, verification, custody, and termination roles around explicit `Terms`: what observers agree can be distinguished, checked, and handed across boundaries.

This consolidated paper replaces the fragmented historical notes previously scattered across `experiments/omega_engine/woland/` and `omega_engine_woland/documentation/`. Historical software scaffolds are retired; what remains are the surviving mathematical ideas, operational fences, finite test witnesses (`RN-011`–`RN-022`), and a prioritized handoff into `src/omega_engine_v0`. Nothing in this paper opens a second engine or grants verification verdicts any operational authority (`AuthorityEffect: None`).

## 2. Relationship to the Two Rules and Projection Obstruction

Project Anomalon's core problem asks how a system learns from failure which distinctions a demand forces versus which artifacts its own representation imposed ([`paper_foundation.md`](paper_foundation.md), [`ANA-012-LGGR`](../ANA-012-LGGR/paper.md), [`ANA-013-CODA`](../ANA-013-CODA/paper.md)):

- **Two Rules & LGGR (Local Green, Global Red):** Local checks often pass (`local green`) while pairwise overlaps or global invariants contradict (`global red`), as demonstrated finitely by the 4-vertex star counterexample (`RN-018`).
- **Projection Obstruction (`RN-011`–`RN-013`):** Re-refining data on an already coarsened carrier cannot recover distinctions erased by a projection (`forget` vs `refine_by_retained` vs `lift`). Recovering missing distinctions requires an explicit representation enlargement (`lift`) supplied from declared `Terms`.
- **Two Structural Invariants (`ACCOUNT.md`):**
  1. Never conflate `Phi` (cochain/repair defect), `floor` (dual lower bound), `residual` (`Gamma_2`), `epsilon` (declared tolerance), and `C` (resource cost).
  2. *"Woland cannot remove `Phi`"*—compaction, routing, or narrative summarization must never mask an undischarged defect or unresolved obligation (`RN-015`).

## 3. The Retinue and Cognitive Diversity

Woland is not solely an adversarial reviewer, and a Retinue specification is **never** a prescription for 22 mandatory sequential LLM calls. Each of the 22 canonical employees (`omega_engine_woland/the_master_and_margarita/wolands_retinue.yaml`, `src/omega_engine_v0/src/domain/retinue.rs`) plus the 3 target antipatterns (`Berlioz`, `Nikanor Bosoy`, `Aloisy Mogarych`) represents a distinct cognitive capability invoked only when demanded (`001_retinue.md` §3). Crucially:

- **Demand criticism** (`Hella`, intake geometry, `no_llm`) precedes generation (`entryway.rs`).
- **Candidate construction** (`Begemot`, `E_surprise`, "wild first, precision later") is kept separate from **structural opposition** (`Koroviev`, `E_nocebo`, LGGR defects).
- **Evidence custody** (`Levy Matvei`, `Aphranius`, `Bengalsky`) audits bytes, async job reality, and rhetorical hype separately from candidate plausibility.
- **Whole-representation criticism** (`Polina`, `E_polina_gauge_breaker`) punctures circular frames and refinement basins rather than nibbling at local typos.
- **Duality & honest disagreement** (`Margarita`) refuses to wash out incompatible witnesses (`Gamma_2 > 0`).
- **Relevance & termination** (`Woland`, `Jeremy`, `Azazello`, `Abadonna`) keep work bounded and anchored to the actual task.

Model configurations (`ModelAssignment` with `primary` and optional explicit `alternative`) are strictly decoupled from employee identity; every V0 turn logs the actual answering `provider`, `slug`, and `endpoint`. Human boundaries—care, compassion, cooperation, forgiveness, independent judgment (`Yeshua`, `Liudmila`, `Jeremy`)—stay outside numerical utility maximization, and legacy persuasion/manipulation fragments remain quarantined as defensive recognition fences only.

## 4. Nonlinear Teamwork and Coalition Selection

Sequential chain-of-thought propagation induces reviewer herding. Historical investigations (`shared_teamwork.md`, `seat_cover_correspondence.md`, `retinue_schedules.yaml`) establish four nonlinear orchestration mechanisms (`001_retinue.md` §4, `002_operating_calculus.md` §2.2):

1. **Selective Activation & Schedules:** Default execution uses compact subsets (`FORGE_ORDER = ["hella", "begemot", "koroviev", "woland"]` -> `the_master`; or `core`: `Hella`, `Azazello`, `Jeremy`, `Koroviev`, `Woland`, `Bezdomny`), activating extra reviewers only `on_findings` or until `quorum3_blind` clean checks.
2. **Blind Review & Targeted Repair:** Under `all_once_blind` and `quorum3_blind`, reviewers inspect the intake and candidate without reading sibling critiques; after repair, `repair_cohort: always_and_finders` re-runs only always-on seats and those seats that raised findings.
3. **Seat-Cover Correspondence (`WSC-01`–`WSC-18`):** Local seat verdicts glue globally iff overlap gauge differences form an exact coboundary (`gauge_glues_iff_overlap_coboundary`). Because acyclic covers still harbor global incompatibilities (`RN-018`), smallest-cover selection cannot rely on pairwise checks alone without holonomy auditing.
4. **Team <-> Operad Compression & Decompression:** Stable verified coalitions may compress into reusable `TypedWolandOperad` workflows (`checked_ddc_reuse.py`), while any unexpected obstruction or `CHECKED_OCCURRENCE_REJECTED` event triggers decompression back into a diagnostic coalition.

## 5. Mathematical Obstruction Diagnosis and Dual Family Elimination

In `src/omega_engine_v0`, Forge repairs currently execute over `GF(2)` constraint systems (`experiments.rs`). Historical Woland work (`merged_final.md` Wave 0/1) paired with sibling runtime crates (`src/omega_engine_v0_runtime/crates/{omega_solvers,omega_functional}`) defines the richer exact rational machinery (`002_operating_calculus.md` §1):

- **Trichotomy:** Classify candidates under exact rational arithmetic into `Exact` (`Phi_1 = 0, Gamma_2 = 0`), `ClosedResidual` (`Phi_1 > 0, Gamma_2 = 0`, basis insufficient), or `ActiveClosureFailure` (`Gamma_2 > 0`, conflicting witnesses blocking `Terminalize`).
- **Dual Certificate Family Elimination (`PFP-06-MARGARITA`):** A feasible dual cocycle (`d_0^* y = 0, |y_e| <= w_e`) with `b^T y > 0` establishes `Phi_1 >= b^T y > 0` for the *entire candidate family* sharing `(d_0, w, b)`, refuting infinitely many parameter tweaks in one exact check without LLM enumeration (`solver_cohomology_simplicial_l1`, `solver_lp_phi1_quotient`).
- **Hodge Decomposition & Distribution Bounds:** `cert_hodge_decomp` separates locally exact gradients from harmonic obstructions, while `cert_phi1_distribution` bounds `Phi_1` against `chi`/cochain distributions.

Wiring `omega_solvers` into `src/omega_engine_v0/src/app/forge.rs` is priority `P0-1` / `P0-2` (`003_research_and_implementation_backlog.md`).

## 6. Operads, Checked Occurrences, and the Epistemic Immune System

- **Operads (`formal_operad_contract.md`, `MOSCOW_OPERADS_DETERMINATION.md`):** An operation qualifies as an operad only with typed input/output sorts, preconditions, deterministic transformation, and verification obligations (`TypedWolandOperad`). `InvocationSnapshot` freezes pre-call JSON operands and SHA-256 digests; `NativeGateOccurrenceChecker` rejects byte drift or declared gate failures (`02 Koroviev`, `06 Margarita`, `10 Annushka`, `14 Natasha`, expanded in `native_model_correspondence.md`) with `CHECKED_OCCURRENCE_REJECTED` and a v4 `NullTree`. Note that `src/omega_engine_v0` itself does not yet own a generic coloured-operad algebra.
- **Prompt Geometry & Empirics:** `PromptGeometryV2` (`ordered-sha256-density-v1`) cleanly partitions `Measured`, `Heuristic`, and `Unmeasured` diagnostics. Empirical gates (`EMP001`–`EMP003`, using optional `Egglog 14.0.0`) enforce syntactic preservation and guard against symbolic-packing traps such as the `14.30x` `COPP-v2-COMPACT` regression.
- **Epistemic Immune System (`domain/antibody.rs`, `Woland v001`):** Rejections require concrete falsifying evidence, scope bounds, and two-step screening (fast structural triage before semantic/oracle confirmation). Deterministic five-rule admission and `Rule-of-N` recurrence govern `AntibodyLedger`, while autonomous loops are blocked from minting `PROMOTED` antibodies without human review.

## 7. Aleph IR Integration and Checked-Task Reuse

Repeatedly re-deriving finite lemmas wastes search budget and risks introducing inconsistent assumptions (`checked_task_reuse.md`, `omega_engine/alephir/ARCHITECTURE.md`). Prior to invoking LLM construction cohorts in Forge, `entryway.rs` (`Hella`) should normalize incoming `Terms` against Aleph IR and checked `checked_ddc_reuse` receipts, discharging matched sub-demands with zero LLM calls while routing only the uncancelled residual to Begemot/Koroviev (`P0-3`). Prompt reuse must enforce strict `Terms` and byte-order equality (`missing != PASS`).

## 8. Research Direction and Refinement-Basin Avoidance

SG0 experimental walks (`experiments/sg0/`) exposed six design requirements (`002_operating_calculus.md` §5):

- **Refinement Basins & Zeno Stagnation:** In `Regge Walk I` (`RW-001..030`), 30 valid rounds refined homology inside a stagnant basin without advancing the target 4D gravitational demand (forcing Branch A/B in `RW-031..040`). V0 must separate mathematical correctness from target progress (`P0-5`) and deploy `Polina` (gauge break) or `Margarita` dual walls to exit Zeno loops.
- **Audacity & Macro-Lift Debt:** Bold `Lambda` leaps must be permitted as *explicit speculation* with intermediate skipped steps tracked in an `OutstandingDebt` list until discharged (`P1-5`).
- **Independent Evaluation Axes (`RN-021`, `RN-022`):** Keep *Correctness*, *Novelty*, *Relevance/Progress*, *Reusability*, *Cost*, and *Preserved Distinctions* independent, paired with mandatory negative controls (`WF52`, `WF53`, `R2-R4` `-0.001` prompt vs `+0.268` host delta).

---

## 9. Verification and Preserved Historical Evidence

### 9.1 Historical `W-RUN` Closure Record (`ANA998-ARCHIVE`–`ANA998-LOCAL`)

`W-RUN` exercised the retired Moscow distillation runner (`matryoshka_distill.py` v1.3, `woland_live_suite.py`; historical paths now absent) strictly offline. Its executable check remains [`code/check_retinue_run.py`](code/check_retinue_run.py), matching string decisions in [`RetinueRun.lean`](../../fm/lean/OmegaEngine/Moscow/Woland/RetinueRun.lean):

- `required_tests_complete = true` and `offline_scope_complete = true` hold *only* for registered offline tests; `w_run_certificate` stays `false`, `w_run_allowed_archive` stays empty (`none`), `T-W-RUN-023` stays `blocked`, `--mode live` returns `2` with `0` socket calls, and held-out `woland/002_first_consolidation.md` and `woland/003_kwik_kwio_and_matryoshka_design.md` stay excluded from `wave0Paths`.
- Near-miss boundary checks (`FULL ` with trailing space refused before `Complete is not Authorized`; single-space fallback rejected via Lean `fallback != ""`; missing `FUGU_BASE_URL` errors before opening a socket) remain string-equality checks, not archive theorems.
- Four Lean kernels in `fm/lean/OmegaEngine/Moscow/Woland/`—`AdditiveRepair.lean`, `ProjectionCertificate.lean`, `DirectedSystem.lean`, and `GradedFactorization.lean`—remain `ON_DISK` / imported by Aleph and were not executed by `W-RUN`.

### 9.2 Finite Rust Evidence (`RN-011`–`RN-022`, `src/omega_engine_v0`)

Twelve research nuggets (`RN-011`–`RN-022`) are backed by finite exhaustive unit tests in `src/omega_engine_v0` (crate `_v0`) and `src/omega_engine_v0_runtime`:

- **`RN-011` (`CHECKED`):** On `Bool x Bool` with constant report and second-bit demand, obstruction `(0, 1)` admits four minimal 2-class repairs (two incomparable on `(0, 2)`): detection does not determine repair (`domain::witness`).
- **`RN-012` (`CHECKED`):** First-bit representation of `Bool x Bool` is internally reduced yet externally inadequate for second-bit demand (`domain::witness`).
- **`RN-013` (`CHECKED` / `IMPLEMENTED`):** `forget`, `refine_by_retained`, and `lift` have distinct signatures; all 9 refinement keys on the retained carrier fail to re-separate merged pairs (`domain::witness`).
- **`RN-014` (`IMPLEMENTED`):** `ResultExposure` attaches dependencies, unresolved obligations, derived provenance, and localized failures with all five sections rendered (`domain::verification`).
- **`RN-015` (`IMPLEMENTED`):** Terminal gate (`domain::gate`) checks `open_obligation` ahead of budget, stall, and verdict across all 64 combinations; `PASS` + open obligation yields `ObligationOpen` (`Reject`).
- **`RN-016` & `RN-017` (`CHECKED` / `DEFINITION`):** Witness composition `W` is *defined* as natural join over shared support variables (commutative over 256 2-element pairs, associative over 4,096 triples), preserving intermediate bindings erased by endpoint composition (`domain::witness`).
- **`RN-018` (`CHECKED`):** Four-vertex star with supports `{0,1}`, `{1,2}`, `{2,0}` over `{0,1,2}` has cycle rank `0` and pairwise compatibility yet zero global states (`domain::witness`), refuting cycle-only global compatibility checks.
- **`RN-019` (`QUALIFIED`):** Joint witness rows over `k` independent binary variables total `2^k` (enumerated `k = 1..=6`; counting step general); bit-dropping codes lack decoders; CSP hierarchy correspondence remains open.
- **`RN-020` (`IMPLEMENTED`):** `TemplateAudit` (`domain::template`) and `tests/template_audit.rs` enforce six-field coverage across all runtime seat templates (`TEMPLATE_AUDIT.md`).
- **`RN-021` & `RN-022` (`IMPLEMENTED`):** `EvaluationRecord` (`domain::evaluation`) separates validity and novelty into independent axes and enforces four provenance classes (`verified` requires a real checker-run reference), recorded in [`evaluation_ledger.md`](evaluation_ledger.md).

---

## 10. Current Implementation Status Summary

As audited against live repository roots (`001_retinue.md` §1, `003_research_and_implementation_backlog.md`):

- **Implemented in `src/omega_engine_v0`:** 22-seat closed roster & Forge cast, 6-stage White Barn workflow, 64-combo terminal gate, `BudgetAccountant`, `AntibodyLedger` Rule-of-N, `PromptGeometryV2`, `Witness` finite operations, `EvaluationRecord`, `TemplateAudit`, and `GF(2)` repair (`experiments.rs`).
- **Implemented in Sibling Crates (not yet wired into `_v0`):** Rational `(Phi_1, Gamma_2)`, Hodge decomposition, and L1 simplicial dual solvers (`src/omega_engine_v0_runtime/crates/{omega_solvers,omega_functional}`); 22+10+3 diagnostic predicates (`omega_engine/crates_rs/omega_woland`); Aleph IR (`src/alephir/`).
- **Prototype / Specified:** Nonlinear blind schedules (`retinue_schedules.yaml`), `checked_ddc_reuse.py`, and four test/crate-pinned blocker fixtures remaining in `omega_engine_woland/documentation/` (`P1-3`).

## 11. Remaining Mathematical and Engineering Obligations

1. **P0 Wiring (`003`):** Connect `omega_solvers` + dual-certificate family pruning + Aleph IR checked reuse + blind coalition scheduling + 6-axis progress/basin alarms into `src/omega_engine_v0`.
2. **WSC-17 (`P3-1`):** Runtime execution traces vs abstract cohomological seat-cover gluing remains open.
3. **Graph-Changing Cochain BQNF & Unrestricted DPO (`P3-2`):** `ConcreteHintDPO.lean` covers only fixed full-source pushouts with root identity complement; unrestricted DPO confluence is unproved.
4. **Rust/JSON/Python Interpreter Equivalence (`P3-3`):** Checked dynamically per case (`NativeModelBridge.lean`), unproved in general.
5. **Cross-Domain Transfer (`P3-4`):** Using an obstruction learned in one mathematical domain to accelerate reconstruction in another remains Project Anomalon's foundational open problem.
