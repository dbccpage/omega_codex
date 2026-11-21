---
id: "DER-89"
code: "WDP-LOCAL-TO-GLOBAL-CONFLUENCE-AND-NORMAL-FORM-QUOTIENT"
title: "wdp_local_to_global_confluence_and_normal_form_quotient"
stage: "06_wdp"
status: "DERIVED"
uuid: "57d27240-f0d3-5f44-a4c7-b3cdb1196ba8"
parents:
  - "OWE-01"
  - "OWE-04"
  - "DER-31"
  - "DER-35"
children: []
ledger_rows:
  - "N14"
  - "N16"
  - "N18"
lean_module: "WitnessedDifference.LocalToGlobalConfluence"
lean_theorems:
  - "reflTransStep_single"
  - "reflTransStep_trans"
  - "normal_form_terminal"
  - "normal_form_unique"
  - "local_to_global_confluence"
  - "normal_form_unique_of_terminating"
  - "eqv_of_reflTransStep"
  - "eqv_of_joinable"
  - "joinable_of_eqv"
  - "eqv_iff_joinable"
  - "canonical_minimizer_elimination"
  - "external_minimizer_subsumption"
  - "kleeneReach2_sound"
  - "kleene_locally_confluent"
  - "kleene_not_confluent"
  - "kleene_not_terminating"
  - "termination_hypothesis_needed"
rust_oracle: "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
test_tiers:
  unit: null
  integration: "code/rust/checks/checks_g02/tests/test_lean_receipts.rs"
  e2e: null
  mutation: "code/rust/checks/checks_g10/tests/test_local_to_global_confluence_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-89: Constructive Newman Lemma, Equivalence-Joinability Coincidence, and Normal-Form Quotient

## §1. Mathematical Statement

**Reading for presentations.** Take the states of a declared step relation as presentations, and call two presentations the same when the equivalence closure `Eqv` of the step relates them. This node states that, for a confluent step relation, sameness is decided by comparing normal forms: if `x` reaches a normal form `n_x` and `y` reaches a normal form `n_y`, then `Eqv Step x y` holds exactly when `n_x = n_y`. The price is stated as hypotheses. Confluence is supplied, or it is obtained from termination and local confluence by the Newman lemma, and those two are supplied in turn. The two reachable normal forms are inputs as well: the module does not state that every state of a terminating relation has a normal form, gives no procedure or step count for reaching one, and states no decision procedure for the final equality on the carrier. The Fin 4 fixture is locally confluent, not confluent and not terminating, so on the Newman route the termination hypothesis cannot be dropped.

### 1.1 Context & Scope
This derivation manuscript records the formal statement, the Lean 4.33.0 correspondence, the executable checks and the falsification boundary for node `DER-89` (`WDP-LOCAL-TO-GLOBAL-CONFLUENCE-AND-NORMAL-FORM-QUOTIENT`), stage `06_wdp`, DAG layer `3_POST_SEAL_SEPARATION_AND_RETENTION`, bucket `DERIVED`, status detail `LEAN4_AND_PYTHON_VERIFIED`. It belongs to rung 5 (Presentation) of `docs/codex_spine.md`. The module is carrier-free: every statement is over an arbitrary declared relation `Step : C → C → Prop` on an arbitrary type `C`. Nothing in it selects a rewrite system, a carrier or a step order.

### 1.2 Formal Mathematical Statement
The node statement, as recorded in `dag/derivation_dag.json`:

> In lean4/WitnessedDifference/LocalToGlobalConfluence.lean, over an arbitrary declared step relation: states that termination (every state Acc under the converse step) and local confluence give confluence by Acc induction (local_to_global_confluence), that confluence gives unique reachable normal forms (normal_form_terminal, normal_form_unique, normal_form_unique_of_terminating), that for confluent steps the equivalence closure coincides with joinability (eqv_of_reflTransStep, eqv_of_joinable, joinable_of_eqv, eqv_iff_joinable) and two states are equivalent exactly when their reachable normal forms coincide (canonical_minimizer_elimination), with external_minimizer_subsumption carried only as an immediate corollary of the selector fields. A Kleene-style fixture on Fin 4 (0<->1, 0->2, 1->3) is locally confluent, not confluent and not terminating, so the termination hypothesis cannot be dropped (kleene_locally_confluent, kleene_not_confluent, kleene_not_terminating, termination_hypothesis_needed). Termination, local confluence and confluence are supplied hypotheses, not derived.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`, `M3_step_history_dynamics`
- **Named hypotheses and free inputs**: `IsTerminating Step` and `IsLocallyConfluent Step` are hypotheses of `local_to_global_confluence` and `normal_form_unique_of_terminating` (named `termination_admission` and `local_confluence_admission` in the Lean header); `IsConfluent Step` is a hypothesis of `normal_form_unique`, `joinable_of_eqv`, `eqv_iff_joinable` and `canonical_minimizer_elimination` (`confluence_admission`). The step relation itself is declared, not derived. In `canonical_minimizer_elimination` the reachability of `n_x` from `x` and of `n_y` from `y`, and the normal-form property of both, are hypotheses.
- **Carrier Domain**: An arbitrary type `C : Type u` with an arbitrary relation `Step`; the negative fixture lives on `Fin 4` with the decidable relation `kleeneStep` (0 ↔ 1, 0 → 2, 1 → 3).

### 1.4 Governing Obligation
Keep the 17 theorems of `WitnessedDifference.LocalToGlobalConfluence` (`lean4/WitnessedDifference/LocalToGlobalConfluence.lean`) checked by `code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs` against the receipt `dag/derivations/06_wdp_presentation/evidence/lean_receipts/wdp_local_to_global_confluence_verification.json`, with every axiom dependency inside the receipt's allowed set (`propext`), no `sorry` and no `Classical.choice`.

### 1.5 Claim Hygiene Scope
- **Kind of claim**: Formal distinction, as named in the Lean header. It is not a structural obstruction beyond the Fin 4 countermodel, not an operational specification of any rewriting procedure, and not a performed witnessing.
- **What it supports**: Under the supplied hypotheses: termination plus local confluence give confluence; confluence gives at most one reachable normal form per state; for confluent `Step` the equivalence closure coincides with joinability; and two states with given reachable normal forms are `Eqv`-related exactly when those normal forms are equal.
- **What it does not support**: That any particular step relation is terminating, locally confluent or confluent; that a reachable normal form exists for a given state; any procedure, cost or step bound for computing a normal form; any reading of the normal form as a least element under a cost. `external_minimizer_subsumption` is an immediate corollary of the two fields of `ExternalCanonicalMinimizer` and carries nothing beyond those fields.
- **Minimum or bound**: None is claimed. The Lean header says the normal form is a representative, not a minimum under any cost.
- **Narrowest defensible claim**: For every type `C` and relation `Step` on it, the quoted implications and equivalences hold in Lean core 4.33.0, and the relation `kleeneStep` on `Fin 4` is locally confluent, not confluent and not terminating.
- **Next test needed**: An instance: a declared step relation of the repository for which termination and local confluence are themselves derived, so that the sameness test `n_x = n_y` is carried for a concrete presentation and not only as a conditional. No such instance is bound to this node (its `children` list is empty).

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.LocalToGlobalConfluence`
- **Source File**: `lean4/WitnessedDifference/LocalToGlobalConfluence.lean`
- **Verification Receipt**: `dag/derivations/06_wdp_presentation/evidence/lean_receipts/wdp_local_to_global_confluence_verification.json` (`verified`: true; `theorems_checked`: 17; toolchain `leanprover/lean4:v4.33.0`; `source_sha256`: `20a7c0fa0927c83f950618637668a2029c60700026ceaa6e1d3c950dbf68e96e`)
- **Direct imports recorded in the receipt**: none
- **Legacy source and differences**: 19L57G1 at revision 217130a, `research/endogenous_continuum/lean/InternalQuotienting.lean`. Per the Lean header this module is a smallest-piece reconstruction, not a copy: the generic definitions are kept, the proofs of `canonical_minimizer_elimination` and of the fixture are new, and the source's restatements of the `Eqv` constructors are dropped.

### 2.2 Primary Declarations & Theorems
Main statements, quoted from `lean4/WitnessedDifference/LocalToGlobalConfluence.lean`; theorem statements have their line breaks collapsed and stop before the proof, definitions and structures are as written:

```lean
theorem local_to_global_confluence {C : Type u} (Step : C → C → Prop) (h_term : IsTerminating Step) (h_lc : IsLocallyConfluent Step) : IsConfluent Step
theorem normal_form_unique {C : Type u} (Step : C → C → Prop) (h_conf : IsConfluent Step) {x n₁ n₂ : C} (h₁ : ReflTransStep Step x n₁) (h₂ : ReflTransStep Step x n₂) (hnf₁ : IsNormalForm Step n₁) (hnf₂ : IsNormalForm Step n₂) : n₁ = n₂
theorem normal_form_unique_of_terminating {C : Type u} (Step : C → C → Prop) (h_term : IsTerminating Step) (h_lc : IsLocallyConfluent Step) {x n₁ n₂ : C} (h₁ : ReflTransStep Step x n₁) (h₂ : ReflTransStep Step x n₂) (hnf₁ : IsNormalForm Step n₁) (hnf₂ : IsNormalForm Step n₂) : n₁ = n₂
theorem eqv_iff_joinable {C : Type u} (Step : C → C → Prop) (h_conf : IsConfluent Step) (x y : C) : Eqv Step x y ↔ Joinable Step x y
theorem canonical_minimizer_elimination {C : Type u} (Step : C → C → Prop) (h_conf : IsConfluent Step) {x y n_x n_y : C} (hx : ReflTransStep Step x n_x) (hy : ReflTransStep Step y n_y) (hnf_x : IsNormalForm Step n_x) (hnf_y : IsNormalForm Step n_y) : Eqv Step x y ↔ n_x = n_y
theorem external_minimizer_subsumption {C : Type u} (Step : C → C → Prop) (M : ExternalCanonicalMinimizer Step) {x n : C} (hx : ReflTransStep Step x n) (hnf : IsNormalForm Step n) : M.select x = n
theorem termination_hypothesis_needed : IsLocallyConfluent kleeneStep ∧ ¬ IsConfluent kleeneStep ∧ ¬ IsTerminating kleeneStep
```

All 17 theorems bound to this node, with the axiom dependencies the receipt records for each:

- `reflTransStep_single`: no axioms
- `reflTransStep_trans`: no axioms
- `normal_form_terminal`: no axioms
- `normal_form_unique`: no axioms
- `local_to_global_confluence`: no axioms
- `normal_form_unique_of_terminating`: no axioms
- `eqv_of_reflTransStep`: no axioms
- `eqv_of_joinable`: no axioms
- `joinable_of_eqv`: no axioms
- `eqv_iff_joinable`: no axioms
- `canonical_minimizer_elimination`: no axioms
- `external_minimizer_subsumption`: no axioms
- `kleeneReach2_sound`: `propext`
- `kleene_locally_confluent`: `propext`
- `kleene_not_confluent`: `propext`
- `kleene_not_terminating`: `propext`
- `termination_hypothesis_needed`: `propext`

### 2.3 Axiom Audit & Proof Tactics
The receipt `dag/derivations/06_wdp_presentation/evidence/lean_receipts/wdp_local_to_global_confluence_verification.json` records the axiom dependencies of each theorem under Lean core 4.33.0, no Mathlib. Tally over the 17 theorems: none: 12; propext: 5. Allowed set in the receipt: `propext`. No theorem depends on `sorryAx` or `Classical.choice`. The Newman lemma is carried by `Acc` induction on the converse of `Step` (`IsTerminating` says every state is accessible under that converse). The five theorems that depend on `propext` are the Fin 4 fixture theorems `kleeneReach2_sound`, `kleene_locally_confluent`, `kleene_not_confluent`, `kleene_not_terminating` and `termination_hypothesis_needed`; the twelve general theorems depend on no axiom.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Rust Oracle / Check Program**: `code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs` (builds the scoped Lean module and takes the census of each theorem's axiom dependencies; it is the first entry of this node's `python_checks`)
- **Second registered check**: `code/rust/checks/checks_g10/tests/test_local_to_global_confluence_mutations.rs` (statement mutations of the Lean source that must fail to compile; gated by `OMEGA_TEST_LEAN_MUTATIONS=1`)
- **Rust Kernel Workspace**: none bound to this node in the DAG record.
- **Separate model of the mathematics**: the Rust kernels listed in the node's `artifacts.rust_modules` (finite checks only); the two checks above act on the Lean source.

### 3.2 Algorithmic Complexity
No complexity statement is made. The general theorems are implications between propositions about an arbitrary relation and specify no procedure. The fixture theorems are closed statements about a four-element carrier; `kleeneReach2` is a Bool check of reachability in at most two steps on that carrier, with `kleeneReach2_sound` relating it to `ReflTransStep`.

### 3.3 Exact Arithmetic & Refusal Semantics
No numeric computation occurs. There is no refusal path: a step relation that is not confluent does not satisfy the hypotheses, and the theorems then say nothing about it.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
The node would be falsified by a Lean core derivation of `False` from the stated hypotheses, by a receipt whose `source_sha256` no longer matches `lean4/WitnessedDifference/LocalToGlobalConfluence.lean`, by an axiom outside the allowed set appearing in the census, or by one of the mutations of §4.2 compiling.

### 4.2 Concrete Negative Controls & Countermodels
- Lean negative fixture: `termination_hypothesis_needed` states `IsLocallyConfluent kleeneStep ∧ ¬ IsConfluent kleeneStep ∧ ¬ IsTerminating kleeneStep`, with its parts `kleene_locally_confluent`, `kleene_not_confluent`, `kleene_not_terminating`.
- Statement mutations in `code/rust/checks/checks_g10/tests/test_local_to_global_confluence_mutations.rs`, each of which must fail to compile: `M1_newman_without_termination`, `M2_fixture_confluent`, `M3_fixture_terminating`, `M4_eqv_joinable_without_confluence`, `M5_normal_form_unique_drop_nf`, `M6_minimizer_elimination_drop_confluence`, `M7_subsumption_drop_normal_form`, `M8_terminal_any_reach`.

### 4.3 Test Suite Integration
- **Unit Tier**: none bound to this node.
- **Integration Tier**: `code/rust/checks/checks_g02/tests/test_lean_receipts.rs` (every registered receipt matches its Lean source hash and schema; this module is registered in `code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs`).
- **End-to-End Tier**: none bound to this node.
- **Mutation Tier**: `code/rust/checks/checks_g10/tests/test_local_to_global_confluence_mutations.rs`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `OWE-04`, `DER-31`, `DER-35`
- **Downstream Children**: none

Edges as recorded in `dag/derivation_dag.json`:

- from `OWE-01` (requires_admission; OWED; Constructive Type-Theoretic Host Substrate (S0)): Uses Lean 4 core inductive ReflTransStep, Eqv, Acc, and propext only in the Fin 4 fixture.
- from `OWE-04` (requires_admission; OWED; Post-Seal Unfreezing Mechanisms: Multiplicity, Indexed Family, or Dynamics (M1-M3)): Uses M3 step/history dynamics: a declared step relation and its multi-step closure.
- from `DER-31` (derives; DERIVED; Witnessed-Difference Free Path Category, Question-Preserving Context Congruence, and Compressed History Quotient): Question-preserving history quotients frame quotients by an equivalence closure; DER-89 supplies the normal-form representative under confluence.
- from `DER-35` (derives; DERIVED; Witnessed-Difference Relational Retention, Greatest Bisimulation Quotient, Descending Refinement Stabilization, and Reachability Acyclicity): Step-relation quotients and reachability acyclicity in RelationalRetention frame the termination-plus-local-confluence route to confluence and normal-form classes.
