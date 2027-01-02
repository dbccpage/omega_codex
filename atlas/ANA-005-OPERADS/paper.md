# ANA-005-OPERADS: Foundations of Skills, Rules, Patterns, and Their Negative Counterparts

**Package ID:** `ANA-005-OPERADS` (historical working identifier `ANA-054-OPERADS`; preserved internal claim prefix `ANA054-C01`…`ANA054-C36` plus `ANA005-C37`…`ANA005-C49`)
**AuthorityEffect:** `None`
**authorized_by:** `None`
**Scope:** Foundational mathematical definitions, Lean 4 mechanization, source crosswalk, and Omega Engine V0 Rust/Python correspondence.
**Evidence Tags Used:** `DEFINITION`, `PROVED`, `CHECKED`, `ASSUMED`, `REFUTED`, `CONJECTURE`, `OPEN`.

---

## 1. Motivation & Historical Numbering Correspondence

The Omega Codex repository accumulates operational knowledge under several overlapping terms—**Skill**, **Rule**, **Pattern**, **Anti-Skill**, **Anti-Pattern**, **Antibody**, **Operad**, and **Operator**—and the proposed term **Anti-Rule**. Prior audits established that multiple subtrees assign incompatible mathematical types to identical names (for instance, three incompatible `ColouredOperad`/operad APIs in Python and an uninstantiated symmetric operad contract alongside a concrete planar coloured grafting kernel in Lean).

This revision reconciles these objects under the smallest coherent mathematical framework sufficient for **Omega Engine V0**, without creating a new engine or registry and without overwriting existing Moscow operad theory.

### Historical Correspondence: `ANA-054` and `ANA-005`

`ANA054-C01` [`ESTABLISHED`]: Commit `168d79a1e8` created the initial empty scaffold under `atlas/ANA-054-OPERADS/`; commit `f10fc9900b` populated `paper.md`, `paper_claim_ledger.md` (`ANA054-C01`…`ANA054-C36`), `CROSSWALK.md`, `lean/`, and `rust/` (`ana054_operads`); commit `9a75d93d62` ("atlas refactor") relocated the directory to `atlas/ANA-005-OPERADS/` while retaining internal `ANA-054` / `Ana054Operads` identifiers and claim IDs. All 36 prior claim identifiers (`ANA054-C01`…`ANA054-C36`) are preserved in [paper_claim_ledger.md](paper_claim_ledger.md), while new foundational claims introduced in this consolidation carry IDs `ANA005-C37`…`ANA005-C49`.

---

## 2. Source-Grounded Crosswalk & File Audit

### 2.1 Pin-to-Main Verification of Historical Sources (`A`–`I`)

Git tree comparisons (`git diff <pin>..origin/main -- <path>`) confirm **zero byte-level divergence** (`0` diff lines) between `origin/main` (`bb57ce990d`) and pins `A`, `B`, `C`, `E`, `F`, `G`, `H`, `I` (while pin `D`, `omega_engine_operads/skills`, differs only in 4 files under `skills/woland/` updated in PR #2010), though several live runtime crates also have relocated or parallel mirrors in `omega_engine/crates_rs/`.

| Pin | Historical Path & Revision | Tracked Files | Current Canonical Owner(s) on `origin/main` | Primary Role in Estate |
|---|---|---:|---|---|
| **A** | `omega_engine_eis/antiskills` (`be71ab77`) | 26 | `omega_engine_eis/antiskills/` (`schema.json`, `ooutwire/`, `admitted/`, `fixtures/`) + Rust mirror `omega_engine/crates_rs/omega_epistemic_immune_system/` | Anti-skill JSON schemas, deterministic dual-control fixtures, admitted vs. quarantined artifacts |
| **B** | `omega_engine_operads/rules` (`be71ab77`) | 47 (41 `.md`) | `omega_engine_operads/rules/` (`core/`, `math/`, `engineering/`, `swarms/`, etc.) | Declarative markdown rule register (`113` `RULE_*` IDs; `AuthorityEffect: None`; `ENFORCED`/`PARTIAL`/`CANDIDATE`) |
| **C** | `omega_engine_operads/skill_operad` (`9c360680`) | 33 | `omega_engine_operads/skill_operad/` (`OWNERSHIP.md`, `yaml/`, `json/`, `skill_compiler/`) | Registry schemas (`01`–`06`), Composition matrix, non-symmetric coloured multicategory (`OWNERSHIP.md`) |
| **D** | `omega_engine_operads/skills` (`436da06d`) | 453 (229 dirs) | `omega_engine_operads/skills/` + catalog contract `omega_engine_operads/catalog/contracts/v1/typed_capability.schema.json` | Procedural `SKILL.md` specifications (`oewas.typed-capability.v1`), `AuthorityEffect: None` |
| **E** | `omega_engine/moscow/operads/anti_pattern_hunter` (`4fb09ff1`) | 3 `.py` | `omega_engine/moscow/operads/anti_pattern_hunter/` (`scanner.py`, `lean_comment_stripper.py`) | Syntactic regex/line anti-pattern scanner emitting `PatternFinding` / `ScanReceipt` |
| **F** | `omega_engine/moscow/operads` (`98a45fce`) | 2,046 | `omega_engine/moscow/operads/` (`domain/`, `application/`, `encyclopedia/patterns/`, `tests/`) | Encyclopedia patterns (`99` `anti/`, `100` `helpful/`), Python DDD domain aggregates, Anti-Skill v2 admission runtime |
| **G** | `src/omega_engine_v0_runtime/crates/omega_operad_theory` (`5f8acc84`) | 46 | Parallel identical source in `src/omega_engine_v0_runtime/crates/omega_operad_theory` and `omega_engine/crates_rs/omega_operad_theory` | 5-tier general Rust operad theory (`foundation`, `kernel`, `realization`, `deformation`, `applications`) |
| **H** | `src/omega_engine_v0_runtime/crates/omega_operad_canon` (`bbc1a531`) | 9 | `omega_engine_v0_runtime/crates/omega_operad_canon` + `omega_engine/crates_rs/omega_operad_canon` + `atlas/ANA-005-OPERADS/rust/` (`ana054_operads`) | Closed canon vocabularies (`Family`, `Status`, `OperadType`, `OperadColour`, `TermsFacet`) |
| **I** | `omega_engine/crates_rs/pfp_operads` (`b25aee13`) | 175 | `omega_engine/crates_rs/pfp_operads/` (`src/laws.rs`, `src/ledger.rs`, `src/repair.rs`, `src/families/immune_port.rs`) | PFP host checks, failure ledger, bounded repair protocol, and `ImmuneScreenPort` |
| **Lean** | `fm/lean/OmegaEngine/Moscow/Operads/` | 7 `.lean` | `fm/lean/OmegaEngine/Moscow/Operads/{Colours,Planar,Subcolours,Polarized,WolandSwarm,AxiomAudit}.lean` | Sovereign Lean 4 planar coloured grafting kernel, 4-polarity EIS calculus, Treg supervision, two-signal gate |

**Correction to prior v0.1.0 inventory (`ANA054-C25`):** Previous prose in `CROSSWALK.md` recorded `pfp_operads` and `operad_canon` contents as `NOT ESTABLISHED` due to remote GitHub API rate limits (HTTP 429) and an older path `src/omega_engine/`. Direct local inspection at `origin/main` removes that retrieval gap for `omega_engine/crates_rs/pfp_operads`, `omega_operad_canon`, `omega_operad_theory`, `omega_epistemic_immune_system`, `omega_operads`, and `omega_symbol_game_runtime`.

### 2.2 Semantics Over Directory Names (Filename ≠ Type)

Inspection of `omega_engine_operads/skills/` shows **19** `SKILL.md` directories named with `*rule*`, `*pattern*`, `*antipattern*`, or `*antibody*` suffixes (including `woland-assigned-outcome-rule`, `woland-proof-scope-rule`, `woland-strict-input-pattern`, `woland-silent-coercion-antipattern`, `woland-input-coercion-antibody`, and `auto-anti-pattern-lint`). Reading their contents confirms that these files are **prompt-time capability guidance specifications** (`oewas.typed-capability.v1`, `Unadmitted`, `AuthorityEffect: None`); they instruct an agent how to run a review workflow and explicitly disclaim installing executable rules, detectors, or antibodies. Conversely, syntactic files in `omega_engine_operads/rules/` carry `AuthorityEffect: None` and serve as prose specifications unless backed by Rust or Python verifier code. Classification in this paper therefore follows **semantic type and verification role**, never filesystem placement.

---

## 3. The Smallest Sufficient Underlying Calculus

### 3.1 Anchoring in Anomalon Primitives & the Two Rules

Omega Engine rests on six core Anomalon primitives (`Witnessed difference`, `Presentation`, `Demand`, `Obstruction`, `Continuation`, `Repair`) and two meta-level transition rules (formalized in `fm/lean/Aleph/Core/0.3.TwoRulesObstructionAlgebra.lean`):

- **R1:** Remove an obstruction.
- **R2:** Otherwise, build structure.

Evaluating whether the six candidate concepts (`Skill`, `Rule`, `Pattern`, `Anti-Skill`, `Anti-Rule`, `Anti-Pattern`) require six irreducible mathematical primitives yields a sharper reduction (`DEFINITION` + `PROVED` in `lean/Foundations.lean`):

1. **Three Positive Underlying Roles (`PositiveRole`):** Every positive object collapses cleanly into one of three mathematical roles:
   $$\text{Transformation}\;(\text{Skill}) \qquad \text{Constraint}\;(\text{Rule}) \qquad \text{Recognition}\;(\text{Pattern})$$
   - **Transformation (What can be done?):** Partial typed mapping $C \times X \rightharpoonup Y$ grounded operationally as nodes in a planar coloured grafting tree (`OperadOp` / `PlanarTree`).
   - **Constraint (What must be preserved?):** Scoped predicate $C \times \tau \to \mathsf{Prop}$ (or decidable checker) restricting admissible states, steps, or compositions under declared `Terms`.
   - **Recognition (What structure is present?):** Presentation classifier $\text{Pres} \to \mathsf{Option}\,\text{Epitope}$ supplying Signal 1 structural matching without claiming obstruction or authority.

2. **Negative Objects as Witnessed Failures & an Epistemic Immune Calculus:**
   The negative terms (`Anti-Pattern`, `Anti-Skill`, and candidates for `Anti-Rule`) are **not** symmetric negative algebraic inverses of the three positive roles. Instead, they form an **epistemic calculus over witnessed failures** linking presentations, obstructions (`RefusalCode` / `FindingRecord`), bounded repairs (`CorrectiveOp`), two-signal confirmation (`twoSignalScreen`), false-positive supervision (`tregSupervise`), and scoped non-authoritative admission.

3. **Status of the Two Rules (`R1`, `R2`):** `MetaRuleStep` (`repairR1` | `extendR2`) sits one level **above** domain `ScopedRule` constraints: `R1` governs when an obstruction-reducing transition (`CorrectiveOp` / `applyRepairStep`) is required; `R2` governs constructive continuation (`composeAt` / `graftAt`) once active obstructions clear. Treating `R1`/`R2` as ordinary repository lint rules conflates transition control laws with domain predicates.

---

## 4. Six Concepts Defined & Verdict on `Anti-Rule`

### 4.1 `Skill` (`DEFINITION` / `PROVED`: `SkillDecl`, `skill_apply_sound`, `OperadOp`)

A **Skill** is a reusable, partial typed transformation parameterized by context and declared `Terms`:
$$\text{Skill} : \text{Context} \times \text{Input} \rightharpoonup \text{Option}\;\text{Output}$$
equipped with precondition $\text{pre}(c, x)$, postcondition $\text{post}(c, x, y)$, preserved-distinction invariant $\text{preserves}(c, x, y)$, and typed refusal (`SkillOutcome.refused code`).

Five artifacts must stay strictly separated:
1. **Declaration** (`SkillDecl` / `SKILL.md`): static interface, preconditions, `Terms`.
2. **Executable Implementation**: Rust binary (`operad_runtime::execute`), Python callable, or `PlanarTree` of checked `OperadOp`s.
3. **Execution**: concrete trace $(c, x) \mapsto y$ or refusal.
4. **Verified Result**: `VerifiedExecution` binding execution to `SkillDecl.Sound` (Theorem `skill_apply_sound`, `PROVED` in Lean with zero axioms).
5. **Reusable Correctness Receipt**: scoped audit artifact carrying `AuthorityEffect.none`.

Note that many `SKILL.md` files in `omega_engine_operads/skills/` supply declarative instructions only (Item 1) rather than executable verified transformations (Items 2–5).

### 4.2 `Rule` (`DEFINITION`: `ScopedRule`, `RuleModality`)

A **Rule** is a scoped constraint $\text{holds} : \text{Context} \times \text{Trace} \to \mathsf{Prop}$ restricted by applicability predicate $\text{scope} : \text{Context} \to \mathsf{Prop}$ and `Terms`. A rule's verification condition and enforcement depend strictly on `RuleModality`:
- `mathematicalLaw` (formal proposition; falsifiable by one counterexample);
- `invariantConstraint` (structural/numeric preservation across transformations, e.g. `ExactRat` non-positivity);
- `prohibition` (normative exclusion of a disallowed transition);
- `contextualDefeater` (scoped exception refining a base rule);
- `governancePolicy` (workflow, naming, or runtime fence; `ENFORCED` only when compiled/tested in code, `PARTIAL`/`CANDIDATE` while prose-only).

### 4.3 `Pattern` (`DEFINITION`: `StructuralPattern`, `PROVED`: `antipattern_context_dependent`)

A **Pattern** is a structural configuration recognizer $\text{recognizeFn} : \text{Pres} \to \mathsf{Option}\;\text{Epitope}$ over states, proofs, source ASTs, prompts, or traces. Recognition supplies a **structural match only** (Signal 1). A match does not establish correctness, a reusable procedure, causal sufficiency, or an actual obstruction. A recurring helpful pattern (e.g., `HP_LN_001`) provides evidence toward proposing a candidate `Skill`, never automatic admission as one.

### 4.4 `Anti-Skill` (`DEFINITION` / `PROVED`: `AntiSkillUnit`, `detection_does_not_imply_repair`)

Recovering the existing estate (`omega_engine_eis/antiskills/schema.json`, `Polarized.lean`, `omega_epistemic_immune_system/src/anti_skill.rs`), an **Anti-Skill** is **not** every failed skill invocation (a skill invocation may fail cleanly on invalid input, missing dependency, or out-of-scope context). Rather, an `AntiSkillUnit` packages four **orthogonal** components (`Polarity4`):
1. A named `FailureClass` capturing a witnessed class of defective or deceptive procedure;
2. A subject-preserving interrogative detector (`NodeAntiOp` with `Polarity.minus`, `O^-`), returning `Option RefusalCode` without mutating the subject (`interrogative_preserves_subject`);
3. An optional proposed repair (`CorrectiveOp`, `Polarity4.corrective`), issuing a non-authoritative `RepairProposal` while preserving original findings verbatim (`corrective_preserves_subject_and_findings`);
4. A deterministic `DualControlFixture` and `EvaluationReceipt` governing whether the detector catches positive defect cases without tripping benign negative controls (`dualControlPassedBool_iff`).

By Theorem `detection_does_not_imply_repair` (`PROVED`), triggering `NodeAntiOp` never implies that `CorrectiveOp.run` repairs the obstruction.

### 4.5 Verdict on `Anti-Rule`: No Irreducible Primitive Required (`PROVED`: `rule_violation_vs_refutation_distinct`)

`Anti-Rule` was evaluated across seven candidate meanings (A–G). Formal analysis in `Foundations.lean` concludes that **no new irreducible canonical primitive named `Anti-Rule` is needed**:

| Candidate Meaning of `Anti-Rule` | Exact Classification in Consolidated Calculus | Formal / Structural Witness |
|---|---|---|
| **A.** Prohibition against a transformation | `ScopedRule` with `.prohibition` modality (`prohibitionRule`) | Already a predicate `fun c t => ¬ permitted c t` (`PROVED`) |
| **B.** Logical negation of a rule | Negated predicate / dual proposition | Not constructively well-typed as a standalone capability (`anti_involution_and_removal_countermodels`) |
| **C.** Witnessed violation of a rule | `RuleViolation r` (`r.scope c ∧ ¬ r.holds c t`) | Witness belongs to the **trace/execution**, not a rule defeating `r` |
| **D.** Counterexample refuting a universal mathematical claim | `ClaimRefutation` proving `¬ (∀ c t, scope c → claim c t)` | Falsifies an alleged theorem/law (`claimRefutation_refutes_universal`) |
| **E.** Defeater blocking rule applicability in a context | `ScopedRule` with `.contextualDefeater` modality (`contextualDefeaterRule`) | Explicit scoped refinement `¬ exception c t → base.holds c t` (`PROVED`) |
| **F.** Rule constraining application of other rules | Meta-level `ScopedRule` or `Treg` threshold supervision | Expressible over rule-evaluation traces without a new primitive |
| **G.** Rule demonstrated to induce obstruction | Deprecated / downgraded rule (`TregAuthorityLevel.diagnosticOnly`, `AdmissionStage.suspended`/`retired`) | Handled by lifecycle revision and `tregSupervise` (`τ = 2/5`, `N ≥ 3`) |

**Separating Witness (`PROVED` in `rule_violation_vs_refutation_distinct`):** Violating a normative constraint (preserving exact arithmetic) produces a `RuleViolation` against that execution trace while leaving the norm valid for compliant traces (`∃ compliant, normExact.holds () compliant`). In contrast, presenting the exact same counterexample against the universal claim "all executions preserve exactness" yields a `ClaimRefutation` proving `¬ ∀ c b, ...`. Because A, E, and F collapse into `ScopedRule`, C and D separate cleanly as **trace/witness objects** rather than rule objects, and G is a lifecycle state transition (`suspended`/`retired`), introducing `Anti-Rule` as an eighth top-level primitive would duplicate existing structures.

### 4.6 `Anti-Pattern` (`DEFINITION` / `PROVED`: `AntiPatternRecognizer`, `antipattern_context_dependent`)

An **Anti-Pattern** is a structural recognition pattern paired with a risk/obstruction association (`AntiPatternRecognizer`), distinguishing three strictly nested layers:
1. **Syntactic Indicator (`indicator : Pres → Bool`):** Regex/AST pattern match (Signal 1, e.g., `anti_pattern_hunter/scanner.py`). Cannot establish an actual bug or theorem defect alone.
2. **Contextual Harmfulness (`harmful : Ctx → Pres → Bool`):** Whether the structural feature induces an obstruction under the active context's `Terms` (Signal 2).
3. **Confirmed Obstruction (`obstruction : Ctx → Pres → Option Obst`):** Independent semantic witness confirming defect in that context.

In `antipattern_context_dependent` (`PROVED`), one presentation (`floatCast`) trips `indicator = true` identically across `approxDisplay` and `exactCertifier`, yet is harmless (`none`) in visualization display and obstructed (`some .dilativeResidual`) inside an exact certifier.

---

## 5. Relationship to Operads and Antibodies

### 5.1 Fencing Incompatible Meanings of "Operad"

As established in v0.1.0 and audited across live source owners, at least **six distinct structures** share the word "operad" in the repository:

1. **Moscow Planar Coloured Kernel (`fm/lean/OmegaEngine/Moscow/Operads/`, `PROVED`):** Concrete `PlanarTree`s over 10 finite colours (`Colour`), partial grafting (`graftAt`), total checked wrapper (`composeAt`), sequential/parallel associativity (`graftAt_seq_assoc`, `graftAt_par_assoc`), normalized unit laws (`normalize_graftAt_left_unit`, `normalize_graftAt_right_unit`), slice confinement (`AgentSlice`), exact integer residual contraction (`treeDeltaPhi_graftAt`), and 4-polarity immune gating (`Polarized.lean`).
2. **Symmetric Operad Contract (`SymmetricOperadSpec.lean` / govt `operad.contract.yaml`, `ASSUMED`/`OPEN` ShapeOnly):** Abstract `P = {P(n), γ, η, Σ}` with total $\gamma$ and $\Sigma_n$ equivariance; explicitly uninstantiated (`0` theorems).
3. **General Rust Operad Theory (`omega_operad_theory`, `CHECKED`):** Multi-tier Rust crate spanning `foundation` (`PlanarColoredOperad`, `SymmetricColoredOperad`, cooperad/Koszul skeletons), `kernel` (`AgentLicense`, `ActionLicense`), `realization`, `deformation`, and `applications::workflow_operad`. Notice `foundation::colored_operad` and `kernel::capability` live alongside each other inside two duplicate mirror trees (`omega_engine/crates_rs/omega_operad_theory` and `src/omega_engine_v0_runtime/crates/omega_operad_theory`).
4. **Canonical Operation Catalog (`omega_operad_canon` / `ana054_operads`, `CHECKED`):** Closed enums (`Family`, `Status`, `OperadType`, `OperadColour`, `TermsFacet`) matching `operad_canon.json`.
5. **Python Skill Multicategory (`omega_engine_operads/skill_operad/`, `CHECKED` prose audit):** Described in its own `OWNERSHIP.md` as a **coloured non-symmetric multicategory**; three unquotiented Python APIs (`ColouredOperad` ×2 and PFP triad), registry not closed under `partial_compose`, and circular `ensure_units`/`validate_units`.
6. **PFP Host & Immune Port (`pfp_operads`, `CHECKED`):** Concrete PFP check/repair engine (`laws.rs`, `ledger.rs`, `repair.rs`, `families/immune_port.rs`) evaluating defect composition and routing repair stages.

### 5.2 Exact Correspondences vs. Analogies

- **Exact Correspondence (`PROVED`):** Executable composite workflows with ordered open ports correspond to well-typed `PlanarTree`s (`WellTyped`), step plugging corresponds to checked `composeAt` / `graftAt`, applicability constraints correspond to `WellTyped`, `GraftGuard`, and `AgentSlice` predicates, and immune screening/repair corresponds to `(NodeAntiOp, CorrectiveOp, evaluateGate4)`.
- **Analogical Only (`REFUTED` if identified directly):** An individual $n$-ary operation or YAML skill table is **not** an operad (arbitrary collections lack closure under substitution and associativity witnesses). A collection of prose `SKILL.md` files does not automatically satisfy `graftAt_seq_assoc`. **Sufficiency Decision (`PROVED` / `CHECKED`):** The existing planar coloured partial-grafting kernel (`moscowPlanarGraftSystem` in `PlanarGraftSystem.lean`) is **sufficient for Omega Engine V0**; no symmetric or higher operad structure is added where concrete demand does not force it.

### 5.3 Antibodies & the Epistemic Immune Calculus

An **Antibody** operates at the **epistemic recognition and response level**, distinct from domain transformations (`Skill`) and from raw syntactic matches (`Anti-Pattern`):
$$\text{Antibody} = \big(\text{Epitope}\;[\text{NodeAntiOp}],\;\text{TwoSignalGate},\;\text{TregSupervisor},\;\text{CandidateLifecycle},\;\text{Terms},\;\text{AuthorityEffect.none}\big)$$
- **Origins:** Antibodies arise from concrete witnessed failure classes: counterexamples, invalid lifts (`Subcolours` swap erasure), demand drift, lost exactness distinctions, stale evidence, over-broad promotion across slices, refinement traps, or failed repairs.
- **Safety Fences (`PROVED` in `antibody_two_signal_and_treg_scoping`):**
  1. Signal 1 alone (`twoSignalScreen true false _`) yields `.diagnosticOnly` — never quarantine.
  2. Signal 2 without an independent observer (`twoSignalScreen true true false`) yields `.twoSignalCollapse`.
  3. Only Signal 1 + independent Signal 2 (`twoSignalScreen true true true`) quarantines, still with `AuthorityEffect.none`.
  4. Learned detectors with false-positive rate above $\tau = 2/5$ ($5 \cdot \text{fp} > 2 \cdot N$ with $N \ge 3$) are automatically downgraded from `.blockingGate` to `.diagnosticOnly` by `tregSupervise` (`treg_downgrades_above_threshold`).

---

## 6. Positive and Negative Structure (Non-Duality & Finite Refutations)

The provisional table pairs positive capabilities, constraints, and structures with negative counterparts, but mathematical inspection shows this pairing is a **partial epistemic correspondence**, **not** an algebraic duality or involution (`REFUTED` in `Foundations.lean`):

| Candidate Algebraic Law | Status | Witness / Countermodel |
|---|---|---|
| $\text{anti}(\text{anti}(x)) = x$ | `REFUTED` | `anti_involution_and_removal_countermodels`: collapsing a constructive `Skill` (`In → Option Out`) to a negative detector forgets transformation content; two distinct valid operations (`opValidA ≠ opValidB`) share the identical non-detection signature (`checkOp = none`). |
| Every positive $x$ has a unique negative $\bar{x}$ | `REFUTED` | Multiple distinct anti-skills/refusal codes can reject the same capability boundary. |
| Removing an anti-pattern yields a valid skill | `REFUTED` | `anti_involution_and_removal_countermodels`: `DemoPres.divByZero` satisfies `indicator = false` (no float-cast anti-pattern) yet remains obstructed (`harmful = true`, `obstruction = some .illTypedTree`). |
| $A \circ H = \text{EMPTY}$ (encyclopedia legacy claim) | `REFUTED` | `anti_helpful_composition_nonempty_countermodel`: in `omega_engine/moscow/operads/encyclopedia/patterns/README.md`, `A ∘ H = EMPTY` was claimed as an algebraic law; on shared pattern elements, an anti-pattern indicator and helpful-pattern matcher can simultaneously fire, or two benign patterns can trigger a downstream anti-pattern. |

---

## 7. Composition Laws & Local-to-Global Obstructions

1. **Positive Sound Composition (`PROVED`):** If $s_1 : C \times A \rightharpoonup B$ and $s_2 : C \times B \rightharpoonup C'$ are individually `Sound` and satisfy `InterfaceCompat s₁ s₂` ($\forall c\,a\,b,\; s_1.\text{pre}\,c\,a \land s_1.\text{run}\,c\,a = \text{some}\,b \implies s_2.\text{pre}\,c\,b$), then `composeSkill s₁ s₂` is `Sound` and preserves invariants (`skill_compose_wellTyped`, `invariant_preserved_under_composition`).
2. **Planar Tree Closure (`PROVED`):** Checked grafting `composeAt t i u = Except.ok r` establishes `WellTyped r` (`planar_compose_sound`), preserves `AgentSlice` containment (`graftAt_preserves_slice`), and preserves non-expansion $\Delta\Phi \le 0$ (`planar_graft_preserves_slice_and_contractive`).
3. **Failure via Hidden Intermediate Obligation (`PROVED`):** `hidden_intermediate_obligation_breaks_composite` models two individually sound steps (`skillApprox` truncating exact `1/3` with `exactTag := false`, followed by `skillExactCertify` requiring `exactTag = true`). Both satisfy their own contracts locally, yet their composition returns `none` because `skillApprox` violates the hidden intermediate exactness obligation.
4. **Locally Satisfiable Rules Globally Incompatible (`PROVED`):** `local_valid_rules_globally_incompatible` constructs two individually satisfiable `ScopedRule`s whose conjunction admits zero compliant traces.
5. **Local Subtrees Violating Global Slice (`PROVED`):** `local_valid_trees_violate_global_slice` grafts two locally valid, locally slice-confined trees (`treeInTechne` and `treeInOoutwire`) into a `WellTyped` composite that exits `sliceTechne`.
6. **Witness Transfer vs. Lossy Collapse (`PROVED`):** Faithful maps preserve and reflect witnesses (`faithful_repr_transfers_witness`, `faithful_subcolour_erasure_preserves_graft`), whereas lossy projections (`lossyProject` equating exact `1/3` with truncated `0/1`) destroy distinguishability (`lossy_repr_breaks_witness_transfer`).

---

## 8. Formation, Verification, & Admission Pipeline

Formation traces must cross explicit verification boundaries before reuse; observed frequency, consensus across models, passing local fixtures, or merged pull requests **never** trigger automatic admission or confer execution authority (`PROVED`):

$$\text{Observation} \longrightarrow \text{Candidate} \longrightarrow \text{Evaluation (Dual Control + Independent Check)} \longrightarrow \text{Verified Finding} \longrightarrow \text{Scoped Admission}\;(\texttt{AuthorityEffect::None})$$

- `cannot_admit_without_independent_verification` (`PROVED`): `tryAdmitCandidate` returns `none` whenever `independentVerified = false` or `dualControlPassed = false`.
- `consensus_fixture_pr_insufficient_witness` (`PROVED`): a submission with `consensusCount = 1000`, `fixturePassCount = 500`, `prMerged = true`, but `independentVerified = false` is rejected.
- `admitted_always_authority_none` (`PROVED`): every admitted `AdmittedRecord` carries `AuthorityEffect.none` and `AuthorizedBy.none`.
- This directly formalizes the Rust admission invariant in `omega_epistemic_immune_system/src/admission.rs` (`ExternalAdmissionRequest` / `assess` requiring distinct independent observations and separation of producer from judge).

---

## 9. Integration with Woland, Aleph IR, and Symbol Game

The six concepts organize directly around the eight-stage Omega execution loop:

| Loop Stage | Responsible Component | Concepts & Mechanisms Invoked |
|---|---|---|
| `DEMAND` | Caller / Host | Typed `Demand` with target input/output `Colour`s and declared `Terms`. |
| `RETRIEVE` | **Aleph IR** + Canon Registry | Canonical representation (`1.2.AlephIR.lean`, `omega_operad_canon`) retrieves exact structural matches (`StructuralPattern`) and faithful normal forms (`faithful_repr_transfers_witness`) without conflating lossy textual similarity with semantic equivalence. |
| `RECOGNIZE` | EIS (`Pattern` / `NodeAntiOp`) | Signal 1 pattern match (`StructuralPattern` / `AntiPatternRecognizer`) flags syntactic epitopes and candidate helpful structures (`Polarity.plus` vs `Polarity.minus`). |
| `SELECT` | **Woland** + **Symbol Game** | Woland selects `AgentSlice`-confined skills (`SwarmSpecialization`), or expands a compressed skill back into multi-seat swarm exploration when `pre`/`InterfaceCompat` fails; **Symbol Game** (`omega_symbol_game_runtime/src/operad.rs`) tests alternative presentations inside `CongruenceIdeal` and guards against `DecoyCandidate` / `AnnihilatorDecoy` traps (`twoSignalScreen`). |
| `EXECUTE` | Checked Runtime | Executes `PlanarTree` via `composeAt` (`operad_runtime::execute`) or `CorrectiveOp` (`R1` obstruction removal before `R2` extension). |
| `CHALLENGE` | Adversarial EIS / `NodeAntiOp` | Independent Signal 2 checker + `tregSupervise` challenges intermediate obligations, lossy lifts (`erase_collapses_swap`), and decoy equivalences. |
| `VERIFY` | Independent Verifier | Lean kernel (`lake build`), Rust tests (`pfp_operads::laws::run_battery`), dual-control oracle (`verify_anti_skill_admission`), generating non-authoritative `Receipt`s. |
| `ACQUIRE` | Scoped Ledger | Candidates failing independent verification remain `unadmitted` (or become failure witnesses fed back to EIS); verified candidates enter scoped catalogs under declared `Terms` with `AuthorityEffect.none`. |

**Compression & Decompression Condition:** A Woland multi-seat team (`WorkflowStage` chain) compresses into a reusable composite `Skill` **when and only when** `portsMatch` + `InterfaceCompat` hold globally across all intermediate handoffs inside an `AgentSlice` (`reduceStages_preserves_portsMatch`); whenever an applicability precondition fails or a cross-slice dependency appears (`local_valid_trees_violate_global_slice`), the skill must decompress back into explicit multi-seat interrogation (`R1` obstruction search).

---

## 10. Ten Real-Artifact Acceptance Examples (§16 Validation)

| # | Required Category | Real Repository Artifact | Exact Classification & Verification Witness |
|---|---|---|---|
| 1 | **Legitimate exact math solver** | `fm/lean/Math/Algebra/RawFractionArithmetic.lean` (`int_eq_of_pos_mul_eq`, `int_le_of_pos_mul_le`) | **`Skill` (`Transformation`):** Exact cross-multiplied integer arithmetic preserving sign/rational equivalence (`exactTag`); kernel-checked Lean proofs (`CHECKED`). |
| 2 | **Proof-verification procedure** | `atlas/ANA-005-OPERADS/lean/AxiomAudit.lean` & `fm/lean/OmegaEngine/Moscow/Operads/AxiomAudit.lean` | **`Skill` (`Verification` / Interrogative Check):** Non-authoritative auditor running `#print axioms` (`lake build Ana054Operads`), rejecting `sorryAx` and custom axioms (`PROVED`). |
| 3 | **Repository engineering rule** | `omega_engine_operads/rules/paths/rl_python_runtime_and_environment_standards.md` (`RULE_PYTEST_WIN_TMP_DIR_001`) | **`Rule` (`Constraint` — `governancePolicy`):** Scoped Windows/pytest execution invariant; enforced only where backed by runtime fixture tests (`AuthorityEffect: None`). |
| 4 | **Helpful reusable solution pattern** | `omega_engine/moscow/operads/encyclopedia/patterns/helpful/lean4/HP_LN_001_zero_sorry_axiom_allowlist.md` (`HP_LN_001`) | **`Pattern` (`Recognition`):** Recognizable Lean 4 structural idiom matching zero-`sorry` proof closures; evidence for a check procedure, not itself an authority gate (`AuthorityEffect: None`). |
| 5 | **Malformed / defective procedure** | `omega_engine_eis/antiskills/ooutwire/truth_boundary_v2/truth-model-self-certification.spec.json` (`AS_OOUTWIRE_MODEL_SELF_CERTIFICATION`) | **`Anti-Skill` (Witnessed `FailureClass`):** Detects `self_certified_pass` and `synthetic_anchor_bypass` where a model asserts truth without an independent oracle; pairs AST/JSON detection with `DualControlFixture` (`CHECKED`). |
| 6 | **Context-dependent anti-pattern** | `omega_engine/moscow/operads/encyclopedia/patterns/anti/python/AP_PY_013_silent_input_schema_coercion.md` & `AP_RS_002_domain_enum_missing_ord.md` | **`Anti-Pattern` (`Recognition + Contextual Harm`):** Silent coercion may pass permissive local prototypes while inducing schema-fidelity obstructions at strict ingress boundaries (`antipattern_context_dependent`, `PROVED`). |
| 7 | **Mathematically invalid universal claim** | `omega_engine/moscow/operads/encyclopedia/patterns/README.md` universal annihilation claim `A ∘ H = EMPTY` | **`ClaimRefutation` (NOT an `Anti-Rule` primitive):** Falsified by `anti_helpful_composition_nonempty_countermodel` (`REFUTED`); anti-pattern and helpful-pattern matchers can co-fire on shared inputs. |
| 8 | **Antibody derived from counterexample** | `omega_engine_eis/antiskills/admitted/truth_boundary_v2/verified-registry.json` & `omega_engine_operads/skills/woland-input-coercion-antibody/SKILL.md` | **`Antibody` (EIS Epistemic Unit):** Built from witnessed coercion counterexamples; separates prompt-level guidance (`SKILL.md`, `Unadmitted`) from dual-control verified registry + `TwoSignalDangerGate` + `tregSupervise` (`CHECKED`). |
| 9 | **Composed workflow with hidden intermediate obligation** | `omega_engine/crates_rs/omega_operads/src/workflow.rs` (`validate_workflow`) + Lean `hidden_intermediate_obligation_breaks_composite` | **`CompositionFailure` (`Skill` composite):** Individual steps satisfy local signatures, yet downstream exactness verification fails when an upstream step erases exactness tags (`PROVED`). |
| 10 | **Revision of previously mistaken rule** | `tregSupervise` in `Planar.lean` + `omega_engine_operads/skills/woland-proof-scope-rule/SKILL.md` | **`Rule` Revision (`contextualDefeater` / `Treg` downgrade):** Replaces an overly broad blocking prohibition (`fp/N > 2/5`, `N ≥ 3`) with `diagnosticOnly` or narrows over-claimed conclusion scope (`PROVED`). |

### 10.1 Empirical workflow skeletons (`docs/operads_workflows/`)

A 20-folder review of the assembled workflow run sets (full census and
fences in `docs/operads_workflows_skeleton_digest.md`) extracted two
broad process families actually run — **not an exhaustive execution
semantics**: direct arms with no host check, multi-call self-critique,
deterministic-replay vs live planning arms, and a pre-dispatch refusal
all occur as variants. **Census fence:** the assembled folder lives in
Jeremy's Windows workspace and is not on GitHub main; this census was
run over the canonical source trees the folders were assembled from
(`experiments/omega_engine/operads/` for Track A, 166 files;
`omega_engine_operads/receipts/` for Track B), and the assembled
folder's stated total of 465 files was not directly recounted.

- **Track A — Pilot / Host-Checked Loop** (`observed` / `finite
  check`). `request -> response -> host_check -> sqlite ledger ->
  run.json + run.sha256`, over 23 `run.json` records. The terminal
  status is a typed outcome: `completed` ×15, `representation_refused`
  ×3, `artifact_validation_failure` ×3, `certificate_refused` ×1,
  `admission_failure` ×1; every record's `accuracy_status` is
  `unscored_no_evaluator_feedback`. Refusals are recorded, hashed
  runs, distinct from each other, from absence, and from completion —
  with one custody exception: the pre-dispatch `admission_failure`
  run has no ledger of calls, because no call was dispatched. The
  checked arms are where the refusals occur, against ungated/direct
  arms that completed; since all records are unscored, this shows in
  this model only that the checked arms exhibited different terminal
  behaviour. It does not show correct discrimination or improved
  accuracy: true/false acceptance and refusal were not measured.
- **Track B — Mutation-Gated Contract Loop** (`observed` / `finite
  check`). `Red -> Minimal Green -> Guard / Mutation Kill -> Restored
  Green -> Final Green`. The guards with a recorded mutation kill are:
  `nonzero_slot_shift`, `inventory_type_guard`, `step_guard`,
  `unguarded_operation_lookup`, `body_byte_binding_guard`,
  `external_digest_guard`, `nested_colour_key_equality`,
  `array_recursion`, `duplicate_guard`, `single_hit_bound`,
  `task_subject_guard` (and further kills listed in the digest). A
  guard claiming *mutation-tested* status must have such a kill, with
  a named mutation, selector test, expected failure and restoration
  evidence; guard validity can also rest on other evidence classes
  (proof, exhaustive finite check, independent comparison), and a
  kill shows sensitivity of one suite to one mutation, not guard
  correctness in general.
- **Lean formalization, repaired** (`lean/Ana054Operads/WorkflowSkeleton.lean`).
  The v1 single operation `seq` was withdrawn as a general
  sequencing: it satisfied `seq witnessed unknown = witnessed`,
  losing an unresolved obligation. The repaired file distinguishes
  three operations with explicit contracts — `WorkflowOutcome.agg`
  (evidence aggregation; lossy; must not authorize completion),
  `WorkflowOutcome.obl` (required-obligation composition; a
  composite is discharged only if every component is,
  `obl_discharged`), and `WorkflowOutcome.seqExec` (sequential
  execution) — and indexes outcomes by demand (`DemandOutcome`,
  `summarize`), with the unindexed algebra demoted to a lossy
  summary of a stated demand list (`summarize_omits_demand`,
  `counterexample_two_demands`). Finite counterexamples are theorems
  (`counterexample_witnessed_candidate_unknown_verification`,
  `counterexample_two_refusals`,
  `counterexample_local_success_global_unresolved`).
  `guardedGraft` over `PlanarGraftSystem` is a guarded composition
  **primitive**, not a formalization of mutation testing; mutation
  evidence has its own contract (`MutationKill`,
  `MutationKill.sensitive`, finite instance
  `mutationKill_guard_removed`). Digest items D1–D7 (unit laws,
  guard conjunction, the mutation-kill contract, a finite host-check
  model, the receipt-binding shape, a planning-pipeline instance, a
  key-uniqueness check) are implemented as finite models/contracts
  with their fences in digest §4. An exhaustive Python truth-table
  check (`docs/workflow_outcome_truth_table_check.py`, exit 0)
  includes a negative control: the v1 operation fails the `obl`
  contract with exactly the two unknown-promotion failures.

**Does not establish:** observed logs do not show general operad
soundness or correctness of any workflow system beyond the recorded
runs; a recorded mutation kill shows one named test went red under
one named mutation on the recorded bytes, not that a guard is
correct or complete; the finite D4/D5 models do not establish the
real host checkers' correctness or SHA-256 custody. These are ledger
claims `ANA005-WF01`–`ANA005-WF06` (renumbered from v1's
`ANA054-C37`–`C40`: the ledger already allocates `ANA005-C37`–`C49`).

---

## 11. Rust & Python Implementation Correspondence (+ V0 Backlog)

| Concept | Lean Declaration (`Ana054Operads` / `Moscow`) | Existing Rust Type(s) | Existing Python Type(s) | Current Behavior | Semantic Discrepancy | Required Repair (V0 Backlog) | Verification Status |
|---|---|---|---|---|---|---|---|
| **Skill** | `Foundations.SkillDecl`, `Planar.OperadOp`, `Planar.PlanarTree` | `omega_operad_theory::foundation::Operation`; `omega_operads::planar::OperadOperation`; `omega_symbol_game_runtime::PromptOperator` | `domain/skill_garden/{SkillDefinition,TypedOp}`, `AgentCapabilityV1` | Rust executes checked grafting & licensing; Python models typed metadata and DAG steps; many `skills/*.md` are prompt specs only. | `omega_operad_theory` is duplicated across `crates_rs/` & `v0_runtime/`; 2 Python `ColouredOperad` classes disagree (`ANA054-C17`). | **(P1)** Designate single Rust workspace path for `omega_operad_theory` & deprecate Python circular `ensure_units()`. | Lean `PROVED`; Rust workspace `CHECKED` (source); Python prose audit |
| **Rule** | `Foundations.ScopedRule`, `Planar.WellTyped`, `Polarized.GraftGuard` | `omega_operad_theory::kernel::AgentLicense`, `ActionLicense`; `pfp_operads::ledger::AdmittedRule`, `laws::LawReport` | `domain/anti_skills/PredicateExpressionV1`; markdown `rules/*.md` (`113` IDs) | Only `7/113` markdown rules are marked `ENFORCED` by executable code; `AgentLicense` enforces term authorization. | Prose rule files lack uniform runtime binding; `RuleModality` (law vs policy vs prohibition) implicit in prose. | **(P2)** Tag every executable gate test with `rule_id` and `RuleModality` in `rules_registry`. | Lean `PROVED`; Rules registry audited (`CHECKED`) |
| **Pattern** | `Foundations.StructuralPattern` | `omega_symbol_game_runtime::OperadTree`, `PromptColourDef` | `anti_pattern_hunter/scanner.py::PatternFinding`; encyclopedia markdown (`100` helpful) | Line/regex matchers emit findings with receipts (`ScanReceipt`); encyclopedia contains markdown idioms. | Encyclopedia `patterns/README.md` still states `A ∘ H = EMPTY`, contradicted in finite model. | **(P3)** Amend `encyclopedia/patterns/README.md` algebraic identity note to Signal-1 match semantics. | Lean countermodel `PROVED`; scanner source audited |
| **Anti-Skill** | `Foundations.AntiSkillUnit`, `Planar.NodeAntiOp`, `Polarized.CorrectiveOp`, `DualControlFixture` | `omega_epistemic_immune_system::AntiSkillSpecV2`, `FailureClass`, `AntiSkillStatus`; `pfp_operads::repair` (`Check`, `assess`, `repair`) | `domain/anti_skills/{AntiSkillSpecV2,AntiSkillEvaluationReceiptV2}`; `application/anti_skill/anti_skill_v2.py` | Rust & Python both separate spec, evaluation receipt, activation profile, and verified registry cleanly. | `AntiSkill` naming in `skills/` overlaps prompt-guidance skills (`Unadmitted`). | **(P4)** Keep strict separation in `typed_capability.schema.json` between `AntiSkillWireV1` and guidance `SkillWireV1`. | Lean `PROVED`; EIS schema & code audited (`CHECKED`) |
| **Anti-Rule** | *(Dissolved: `prohibitionRule`, `contextualDefeaterRule`, `RuleViolation`, `ClaimRefutation`)* | *(None as separate struct; uses `AdmittedRule`, `laws::Violation`)* | *(None as separate class)* | Neither Rust nor Python defines an `AntiRule` type. | Proposed term could tempt callers to conflate trace violation with rule refutation. | **(P0 — Done in spec)** Document non-necessity of `AntiRule` primitive; route violations to `Violation` and refutations to `ClaimRefutation`. | `PROVED` (`rule_violation_vs_refutation_distinct`) |
| **Anti-Pattern** | `Foundations.AntiPatternRecognizer` | `omega_symbol_game_runtime::{DecoyCandidate, AnnihilatorDecoy, RefutationWitness}` | `anti_pattern_hunter::PatternFinding`; `AstAntiSkillFinding`; `encyclopedia/patterns/anti/` (`99` files) | AST & regex scanners detect candidate patterns (`AP_PY_*`, `AP_RS_*`, `AP_LN_*`). | Regex hits (`indicator`) can be false positives without context Signal 2. | **(P2)** Require Signal-2 or contextual harm metadata before escalating `ScanReceipt` hits to quarantine. | Lean `PROVED`; scanner source audited |
| **Antibody** | `WolandSwarm.twoSignalScreen`, `Planar.tregSupervise`, `Polarized.evaluateGate4` | `omega_epistemic_immune_system::{TwoSignalDangerGate, DangerGateVerdict, evaluate_activation}`; `pfp_operads::ImmuneScreenPort`; `omega_operads::immune_guards` | `domain/autopoiesis/antibody_candidate.py`; `application/anti_skill_admission/verifier.py::verify_anti_skill_admission` | Two-signal gate & Treg supervision enforced cleanly in Moscow Lean and EIS Rust (`admission.rs`, `activation.rs`, `danger_gate.rs`). | PFP `ImmuneScreenPort` carries both modern `Fate` and `LegacyFate` transition adapters. | **(P3)** Retire `LegacyFate` once all PFP workflows route exclusively through `TwoSignalDangerGate`. | Lean `PROVED`; Rust/Python source audited |
| **Operad (Kernel vs Canon)** | `moscowPlanarGraftSystem`, `SymmetricOperadSpec` (uninstantiated) | `omega_operad_theory::foundation::PlanarColoredOperad`; `omega_operad_canon::{OperadType, OperadColour}`; `omega_operads::planar::substitute` | `domain/operad/law_audit.py`; `skill_operad` YAML/JSON | Planar substitution works in `omega_operads` & `omega_operad_theory`; canon closed vocabulary in `omega_operad_canon` & `ana054_operads`. | Dual copies of `omega_operad_theory` & `omega_operad_canon`; `skill_operad` labels non-symmetric multicategory "operad". | **(P1)** Consolidate crate workspace resolution between `v0_runtime/` and `crates_rs/`; keep `SymmetricOperadSpec` fenced as `ShapeOnly`. | Lean `PROVED`; Rust/Python correspondence audited |

---

## 12. Outstanding Obligations & Lean Verification Receipt

### 12.1 Prioritized Minimal V0 Integration Backlog

1. **Workspace Deduplication (`P1`, Rust):** Reconcile duplicate source trees `src/omega_engine_v0_runtime/crates/{omega_operad_theory,omega_operad_canon}` vs. `omega_engine/crates_rs/{omega_operad_theory,omega_operad_canon}` into one build graph before expanding V0 adapters.
2. **Rule-to-Gate Linkage (`P2`, Rules/CI):** Map every `CANDIDATE`/`PARTIAL` rule in `omega_engine_operads/rules/` to either a deterministic Rust/Python verifier or explicit `UNENFORCED_POLICY` status; tag Signal-1 regex hits as non-blocking without Signal 2.
3. **Encyclopedia Formula Amendment (`P3`, Docs/EIS):** Update `omega_engine/moscow/operads/encyclopedia/patterns/README.md` so `A ∘ H = EMPTY` is marked `REFUTED` in general and replaced by two-signal contextual composition.
4. **Legacy Adapter Retirement (`P3`, PFP):** Deprecate `LegacyFate` in `pfp_operads/src/families/immune_port.rs` after downstream receipt migration.
5. **Skill Operad Circularity Fence (`P4`, Python):** Deprecate or freeze `ensure_units()` / `validate_units()` in `omega_engine_operads/skill_operad` so no downstream code treats `OWNERSHIP.md` unquotiented multicategories as associative operads.

### 12.2 Unresolved Mathematical Obligations (`OPEN`)

- `OPEN-01` (from `ANA054-C12`/`C14`): No formal instantiation of `SymmetricOperadSpec` ($\Sigma_n$ equivariance with block permutations) or of the 24 govt-contract Lean obligations (`CON-L0…L3`, `GEN-L0…L5`, `META-L0…L13`) exists; not required for V0 planar grafting.
- `OPEN-02` (`CONJECTURE`): Optimal minimal-cost selection among multiple admissible `CorrectiveOp` repairs (`admissible_repair_non_unique`) under coupled $\Delta\Phi$ budgets and Treg sample limits remains open for synthesis optimization.
- `OPEN-03` (`CONJECTURE`): Exact equivalence conditions between `omega_operads::planar::substitute` and Moscow `Planar.composeAt` across all `10` colours await a Rust-to-Lean differential parity replay suite.
- `OPEN-04` (`operads_workflows` §10.1): A census of the assembled `docs/operads_workflows/` folder on Jeremy's box against its stated 465-file total, and correctness of the real Track A host checkers / Track B suites, which have no Lean owners (the D4/D5 finite models do not discharge this).

### 12.3 Lean 4 Verification Receipt

Targeted verification run in `fm/lean` (`leanprover/lean4:v4.35.0`) via:
```powershell
lake build Ana054Operads
```
- **Modules Built (`14` jobs, exit code `0`, zero `sorry` / `admit`, zero warnings in `ANA-005-OPERADS` files):** `OmegaEngine.Moscow.Operads` (`Colours`, `Subcolours`, `Planar`, `Polarized`, `WolandSwarm`, `AxiomAudit`) + `Crosswalk`, `PlanarGraftSystem`, `SymmetricOperadSpec`, `Foundations`, `AxiomAudit`.
- **Axiom Footprint (`Ana054Operads.AxiomAudit`):** All 24 theorems and countermodels in `Ana054Operads.Foundations` plus all 33 crosswalk checks and `moscowPlanarGraftSystem` depend **at most** on `[propext, Quot.sound]`, with **zero** `sorryAx`, **zero** custom axioms, and **zero** `Classical.choice`.
