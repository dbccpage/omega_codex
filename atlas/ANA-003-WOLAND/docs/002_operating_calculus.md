# 002 — Woland Operating Calculus: Obstruction Geometry, Duals, Operads, and Reuse

**Status:** Consolidated V0 Research & Mathematical Specification (`atlas/ANA-003-WOLAND/docs/002_operating_calculus.md`)  
**AuthorityEffect:** `None` (`certified_implies_authorized: false`)  
**Cross-Program Owners:** [`ANA-012-LGGR`](../../ANA-012-LGGR/paper.md), [`ANA-013-CODA`](../../ANA-013-CODA/paper.md), [`ANA-000-ALEPH`](../../ANA-000-ALEPH/paper.md), [`ANA-005-OPERADS`](../../ANA-005-OPERADS/paper.md), [`src/omega_engine_v0_runtime/crates/omega_solvers`](../../../src/omega_engine_v0_runtime/crates/omega_solvers/src/lib.rs), [`omega_functional`](../../../src/omega_engine_v0_runtime/crates/omega_functional/src/lib.rs)

> **Boundary Summary (Claim Hygiene):**
> 1. *What this supports:* Exact operational definitions (under declared finite `Terms`) for `(Phi_1, Gamma_2)` trichotomy, L1 dual certificates (`|y_e| <= w_e, d_0^* y = 0`), Hodge decomposition, seat-cover gluing (`WSC-01..18`), 8-letter DDC tape, checked-occurrence operad verification, `PromptGeometryV2` diagnostics, and SG0 failure diagnoses.
> 2. *What it does not support:* Arbitrary DPO confluence, general Rust/JSON/Python compiler equivalence, HoTT univalence deliverables, or general convergence of finite LLM walks across unbounded problem classes.
> 3. *Narrowest defensible claim:* Pairing exact rational primal-dual obstruction certificates (`omega_solvers`) with Aleph IR task reuse and blind coalition routing offers a concrete mathematical mechanism to prune dead repair families and detect refinement basins before spending LLM turns.
> 4. *Next test needed:* Wire `omega_solvers` (`solver_lp_phi1_quotient`, `cert_hodge_decomp`) into `src/omega_engine_v0/src/app/forge.rs` alongside GF(2) `experiments`, and test family-level candidate pruning against historical SG0 traces.

---

## 1. Original Obstruction Machinery: `Phi_1`, `Gamma_2`, `chi`, and Dual Certificates

Historical Source A (`merged_final.md` Wave 0/Wave 1; `contracts_woland_v0001.py`) and the canonical V0 solver workspace (`src/omega_engine_v0_runtime/crates/omega_solvers`, `omega_functional`) separate **scalar measurements** from the **full witnesses** that justify them (`ACCOUNT.md`, `WOL_DEC_01`, `WOL_DEC_02`).

### 1.1 The Five Mutually Exclusive Quantities (`ACCOUNT.md`)

Never collapse these five quantities into a single score:

| Symbol | Quantity | Role & Witness Boundary | Current Owner |
|---|---|---|---|
| `Phi` / `Phi_1` | Minimum weighted/unweighted cochain defect (`min_{x} ||b - d_0 x||_{1,w}` or exact finite repair floor) | Measures the primal gap over candidate repairs `x`. **Invariant:** *"Woland cannot remove `Phi`"*—relocation, hiding, or summary compression must not lower reported `Phi`. | `omega_functional::phi1`, `omega_solvers` |
| `floor` | Lower bound supplied by a feasible dual certificate `y` | Since `b^T y <= ||b - d_0 x||_{1,w}` whenever `d_0^* y = 0` and `|y_e| <= w_e`, a valid dual witness `y` establishes `Phi >= b^T y` without enumerating all `x`. | `omega_solvers::solver_cohomology_simplicial_l1`, `solver_lp_phi1_quotient` |
| `residual` (`Gamma_2`) | Witness dominance / exact uncancelled closure failure (`Gamma_2 > 0`) | Flags non-exact closure or local-vs-global gluing failure (`LGGR`). Any nonzero `Gamma_2` **blocks** `ExactRepair` and `Terminalize` (fail-closed `WitnessDominance`). | `omega_functional::gamma2`, `omega_woland` PFP-02 / PFP-06 |
| `epsilon` | Explicit approximation / tolerance parameter (where declared, e.g. `epsilon = 0` for exact rational arithmetic) | Distinguishes exact algebraic equality (`0` defect in `Q` or `GF(2)`) from numerical slack; never defaults silently to a positive threshold. | `omega_solvers` exact `num_rational` / `FiniteF2` |
| `C` (Cost) | Resource expenditure (`usd`, `prompt_tokens`, `completion_tokens`, wall ms, calls) | Measures compute/budget spent; never mixed into mathematical validity (`BudgetAccountant`, `RN-021..022`). | `src/omega_engine_v0/src/domain/budget.rs` |

- **Exactness Trichotomy (`Phi_1`, `Gamma_2`):** Solutions classify cleanly into: (i) `Exact` (`Phi_1 = 0, Gamma_2 = 0`), (ii) `ClosedResidual` (valid cocycle structure with provable non-zero `floor` / `Phi_1 > 0` requiring basis/representation lift `Lambda`, *not* parameter tweaking), or (iii) `ActiveClosureFailure` (`Gamma_2 > 0`—inconsistent witnesses or gauge gluing violation).
- **`chi` and Distribution Bounds (`cert_phi1_distribution.rs`, E.7a `OBL-1a`):** Historical Source A references `chi` / Euler-type characteristic and distribution bounds connecting face/edge cochain counts to exact `Phi_1` bounds, realized canonically in `src/omega_engine_v0_runtime/crates/omega_solvers/src/cert_phi1_distribution.rs`. *(Note: symbols in Source A without surviving definitions in code or `ANA-012-LGGR`/`ANA-013-CODA`—such as ad-hoc unindexed heuristic subscripts in unverified brainstorm notes—are marked `UNRESOLVED` in `004_source_consolidation_ledger.json` rather than invented.)*
- **Hodge Decomposition (`cert_hodge_decomp.rs`):** Decomposes cochains orthogonally into gradient (`d_0 alpha`), curl/co-exact (`d_1^* beta`), and harmonic (`ker d_1 \cap ker d_0^*`) components, isolating irreducible topological obstructions (harmonic modes) from local coboundary noise.

### 1.2 Eliminating Repair Families via Dual Certificates (Critical Missing V0 Capability)

Currently, `src/omega_engine_v0/src/app/forge.rs` and `experiments.rs` repair binary `GF(2)` constraint matrices (`(B; P) x = (b_target + Bs; 0)`) or generate candidate hypotheses one cohort at a time. In multi-round research walks, LLMs repeatedly propose candidates inside the **same mathematical carrier/gauge** even when no adjustment of parameters can discharge the obstruction.

A **Margarita primal-dual certificate** (`PFP-06-MARGARITA`, `woland.margarita.verify-duality.v1`) solves this at the *family* level:

1. Given a repair family parameterized over a fixed carrier `(d_0, w, b)` under `Terms`, construct a feasible dual cocycle `y` satisfying `d_0^* y = 0` and box bounds `|y_e| <= w_e` with strictly positive pairing `b^T y > 0`.
2. By weak duality (`Phi_1(b) >= b^T y > 0`), **every** candidate `x` inside that carrier family has defect bounded away from zero—eliminating the *entire infinite/exponential family* in one exact rational check without enumerating or prompting on individual candidates (`NoLiftLaundering`).
3. Only **representation-changing lifts** (Class `Lambda`: enlarging the carrier, changing quotient structure, or adding declared terms `B`) can alter `d_0` and escape the dual obstruction wall.

---

## 2. Operating Mechanics: DDC Tape, Lift Gates, and Seat-Cover Gluing

### 2.1 Eight-Letter DDC Tape and Nine-Bit Up-Lift (`merged_final.md`, `ANA-008-DDC`)

Historical `Woland General Obstruction Solver` (`WIR -> REPAIR -> STRUCTURE`) encodes every step as an 8-letter **Difference Diagnosis Calculus (DDC)** tape over `{E, R, C, I, Lambda, D, M, T}`:
- `E` (Error/Anomaly intake), `R` (Relational / Residual isolation), `C` (Coboundary / Consistency check), `I` (Invariance / Intake hygiene `no_llm`), `Lambda` (Licensed representation lift), `D` (Descent / Decomposition), `M` (Medical/Psychiatric quarantine Class `M` refusal), `T` (Terminalize / Certified record).
- **Nine-Bit Up-Lift Gate:** A `Lambda` lift is admissible only when explicit predicates confirm the obstruction is not syntax (`I`), not resolvable within the fixed basis (`C`), introduces explicitly declared `Terms`, and preserves prior verified facts (Prime 001 Transport + Prime 002 Anti-Cheat).
- **V0 Correspondence:** Implemented in part via `src/omega_engine_v0/src/experiments.rs` (crystallized `discover` rules), `domain/gate.rs` (64-combination gate grid, `RN-015`), and `domain/status.rs`.

### 2.2 Seat-Cover Correspondence (`WSC-01..18` & `RN-018`)

Recovered from `omega_engine_woland/documentation/seat_cover_correspondence.md` (currently retained as a test-pinned blocker):

- **Gluing Criterion (`gauge_glues_iff_overlap_coboundary`):** Local seat verdicts glue into a global section over an overlap cover if and only if pairwise overlap gauge differences form an exact coboundary.
- **Separator Veto (`separator_forbids_seat_glue`):** Any separator witness exposing incompatible distinguishability rows on an overlap forbids naive merging (`Gamma_2 > 0`).
- **Acyclic / Tree Counterexample (`RN-018`, `src/omega_engine_v0/src/domain/witness.rs`):** Pairwise overlap compatibility on cyclic vs tree-like covers does *not* imply global agreement without explicit cycle/holonomy witness checks. Consequently, **smallest sufficient coalition selection** must pick a minimal cover with acyclic/checked overlaps or run explicit holonomy audits (`WSC-17` runtime-to-model correspondence remains an open formal obligation).

---

## 3. Operadic Compression, Checked-Task Reuse, and Epistemic Immune System

### 3.1 Formal Operads and Checked-Occurrence Execution (`formal_operad_contract.md`, `native_model_correspondence.md`)

- **Strict Operad Criteria:** An operation earns `Operad` status only with declared input sort, output sort, applicability precondition, deterministic transformation, and verification obligation (`TypedWolandOperad`). Ad-hoc Python helper functions do not qualify.
- **Pre/Post Binding (`InvocationSnapshot`, `NativeGateOccurrenceChecker`):** Before dispatch, `InvocationSnapshot` freezes canonical JSON operands, operation metadata, input order, and SHA-256 digests. After execution, repeated identical operation names remain distinct postorder occurrences. Known negative triggers (`02 Koroviev: LGGR_DEFECT_DETECTED`, `06 Margarita: dual/tie-break invalidity`, `10 Annushka: signed perturbation failure`, `14 Natasha: coordinate/byte transport corruption`, superseded into full primary owner classification in `native_model_correspondence.md`) abort composition with `CHECKED_OCCURRENCE_REJECTED`, emitting a v4 `NullTree` without silently rewriting earlier receipts.
- **DPO Hint Insertion Boundary (`ConcreteHintDPO.lean`):** Pushout uniqueness is proved in Lean for the concrete full-source-document environment and root-only complement (`hint_pushout_correspondence`), explicitly **not** asserting unrestricted graph-changing DPO confluence, general Rust/JSON/Python compiler equivalence, or HoTT deliverables.
- **Compression / Decompression Cycle:** Verified multi-seat patterns can compress via `TypedWolandOperad` and `checked_ddc_reuse.py` (using Aleph IR task hashes + exact `Terms` matching) so solved sub-demands replay with **zero LLM calls** (`omega_engine_woland/infrastructure/checked_ddc_reuse.py`). When a reused operad fails a boundary/occurrence check on a new task, decompression restores the full coalition.

### 3.2 Epistemic Immune System (`AntibodyLedger`, 2-Step Screening, Human Firewall)

- **Strict Antibody Definition (`domain/antibody.rs`, `Woland v001`):** An antibody names the specific inference or failure mode rejected, exact triggering witness/evidence, declared scope/limitations, and non-equivalence caveats.
- **Deterministic Rule-of-N & Five-Rule Candidate Admission (`src/omega_engine_v0/src/domain/antibody.rs`):** Candidates enter through strict deterministic gates (`five rules`), require recurring independent corroboration (`Rule-of-N`) before active triggering, and are barred from autonomous `PROMOTED` promotion without human review.
- **Two-Step Screening (`merged_final.md`):** Cheap structural hash/pattern triage (`no_llm`) precedes semantic/witness confirmation, eliminating false positives such as bare lexical overlap.

---

## 4. Prompt Geometry, Resource Observation, and Aleph IR Integration

1. **Prompt Geometry (`prompt_geometry_v2.rs`, `prompt_geometry.md`):** Uses deterministic ordered hashing and density features (`ordered-sha256-density-v1`), strictly partitioned by epistemic tag (`Measured` vs `Heuristic` vs `Unmeasured`). Empirical gate `EMP003` (`Egglog 14.0.0`, 10-iteration / 1,024-node cap) checks syntactic extraction fidelity (preserving ordered bytes, roles, boundaries, and repeated occurrences) and caught real constraint-dropping rewrites even when Egglog reported e-graph equality. Prompt geometry is **diagnostic only** and must not invent hidden semantics.
2. **Resource Observation & Accounting (`resource_observation.md`, `domain/budget.rs`):** Pre-call `BudgetAccountant` tracks 3 explicit axes (calls, tokens, USD/est. cost). `COPP-v2-COMPACT` experiments showed compact symbolic prompts can trigger a **14.30x lexical trap** or silently shift output behavior if token amortization (`EMP001`: prefix sizes `1, 2, 9, 10`) is inferred rather than directly measured. Unknown accounting or unpriced fields halt dispatch (`HOLD` / fail-closed).
3. **Aleph IR & Checked-Task Reuse (`checked_task_reuse.md`, `omega_engine/alephir/ARCHITECTURE.md`):** Before prompting an LLM, Woland should decompose demands into canonical Aleph IR nodes, look up checked `Terms`-matched sub-demands (retaining original task bytes and verification receipts), and send only the *unresolved residual* to the smallest coalition.

---

## 5. SG0 Experimental Lessons and Mandatory Negative Controls

Audit of the SG0 walks (`experiments/sg0/`, `regge_walks/`, `two_ships_walks/`, `two_rules_walks/`) and historical Woland tests establishes six non-negotiable design constraints for V0:

| Lesson | Empirical / Historical Failure Observed | Required V0 Mechanism |
|---|---|---|
| **A. Refinement Basins** | `Regge Walk I` (`RW-001..030`) produced 30 rounds of mathematically valid homology / finite-abelian refinements without advancing the target 4D gravitational demand (forcing explicit Branch A/B fork in `RW-031..040`). | Separate correctness verification (`The Master`) from **progress** (`Woland` / `Polina`); trigger gauge-break intervention when homology/basis signatures plateau across rounds. |
| **B. Obstruction Zeno Problem** | Iterative repairs shrink a scalar score step-by-step while `floor` or `Gamma_2` stays positive indefinitely. | Require dual certificates (`Margarita` + `omega_solvers`) to refute whole static-carrier families rather than chasing infinite incremental tweaks. |
| **C. Audacity vs. Discipline** | Either timid micro-edits stall, or bold speculative jumps (`Lambda`) disguise unproved leaps as theorems. | `Begemot` proposes bold `Lambda` lifts explicitly tagged *speculative*; `The Master` & `Bengalsky` keep *proposed*, *executed*, *discharged*, and *proof debt* strictly disjoint. Reward informative falsifications! |
| **D. Adaptive Research Stride** | Single-step lifts waste budget on routine intermediate lemmas. | Permit macro-lifts covering multiple obligations simultaneously provided every intermediate obligation stays tracked in an explicit debt ledger until discharged. |
| **E. Retrieval Before Rediscovery** | Models repeatedly re-derive basic finite-group/cochain lemmas already proved in `fm/lean` or `omega_solvers`. | Query Aleph IR / checked receipts (`checked_ddc_reuse`) before coalition dispatch; pass verified lemmas as frozen `Terms`. |
| **F. Six Independent Evaluation Axes** | Conflating valid prose with novelty or progress rewards fluent rediscovery (`RN-021`, `RN-022`, `evaluation.rs`). | Track **(1) Correctness, (2) Novelty, (3) Relevance/Progress, (4) Reusability, (5) Cost, (6) Preserved Distinctions** separately. |

### Mandatory Negative Controls (Preserved from `W-RUN`, SG0, and Pilot Tests)

- **`WF52` (`0/24` error-free)** and **`WF53` / `GUEST_SHOWCASE_V1RC` (zero delta):** Baseline controls preventing false attribution of host infrastructure gains to prompt text.
- **`R2-R4` Prompt vs Host Ablation (`-0.001` vs `+0.268` LGGR delta):** Showed prompt wording adjustments contributed `-0.001` while host/solver structure drove `+0.268` gain.
- **`EMP002` Injection Containment (`20` attacks + benign controls):** Shape validity and verbal refusal alone are insufficient; SQLite state roundtrip checks against the host oracle are required.
- **`World-B IsolationUnavailable` & Fail-Closed Refusals:** Unavailable tools, missing sandboxes, or missing metrics (`missing != PASS`) must return explicit typed unavailability rather than fallback success.

---

## 6. SG0 Walk Findings (Mined from Retired `experiments/sg0/walks/` Sources)

**AuthorityEffect:** `None`. Extracted from deduplicated walk records (`plan_and_results.md`, `live-{ledger,replay,run}.jsonl`, `regge_walk_expedition_i/ii`, `two_rules_walks_i`, `run_two_ships_walk.py`). Machine-readable Two Rules trace rows live in [`atlas/ANA-002-MOSCOW/.codex/trace/historical/sg0_walks_trace.jsonl`](../../ANA-002-MOSCOW/.codex/trace/historical/sg0_walks_trace.jsonl).

- **Action / Guard / Preservation Triad (`TR-015`, `TR-018` — finite host-checked):** Separate (1) object-level actions (`R1` repair / `R2` construct), (2) guard status (`witnessed obstruction` / `exhaustive absence` / `unresolved` — total finite comparison under unchanged terms decides existence or absence; partial search does not), and (3) preservation contract (repairs must not silently weaken demand, carrier, coverage, or acceptance terms).
- **Basin-Escape Confirmation (`regge_walk_expedition_i` -> `ii`):** In Expedition I, `move_class` tallied `36 ambiguous`, `24 neither`, and `0` pure escapes out of the abelian/SNF refinement basin. Expedition II explicitly separated Branch A vs Branch B against an identical ordering-sensitive demand `D` (`OP-SEPARATE`, `OP-COMPARE`, `AB-FAKE-ESCAPE`).
- **Runner Safeguards (`run_two_ships_walk.py`, unscored scaffold — NOT executed):**
  1. *Pre-dispatch cost gate:* Halt when `spent + (len(prompt) + MAX_TOKENS) * PRICE_PER_TOKEN_UPPER > BUDGET_USD` (`BUDGET_USD = 0.0` default).
  2. *Subordinate `next_prompt`:* A model-suggested refinement never replaces the host's scheduled task; conflicts log as antibody instances.
  3. *Closing audit gate:* Refuse a closing outcome (`TS-030`) unless prerequisite audit records (`TS-026`, `TS-028`) exist, parse, and contain `claims`.

