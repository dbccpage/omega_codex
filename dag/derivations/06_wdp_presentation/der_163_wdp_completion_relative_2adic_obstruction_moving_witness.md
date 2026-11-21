---
id: "DER-163"
code: "LGGR-COMPLETION-RELATIVE-2ADIC-OBSTRUCTION-MOVING-WITNESS"
title: "lggr_completion_relative_2adic_obstruction_moving_witness"
stage: "06_wdp"
status: "DERIVED"
uuid: "ece34e61-5043-5e8e-a6cf-8309891debe3"
parents:
  - "OWE-01"
  - "TFQ-0645"
children: []
ledger_rows:
  - "N14"
  - "RT-07"
lean_module: "WitnessedDifference.CompletionRelativeObstruction"
lean_theorems:
  - "x_eq_neg_sum"
  - "thread_identity"
  - "two_pow_dvd_neg_two_pow"
  - "stage_solvable"
  - "stage_compatible"
  - "no_integral_solution"
  - "local_solvable_global_unsolvable"
  - "shifted_equation_has_solution"
  - "findIn_some"
  - "findIn_none"
  - "firstCol_some"
  - "firstCol_none"
  - "decode_agrees"
  - "stage_factors_iff"
  - "moving_witness_below"
  - "moving_witness_all"
  - "fin_states_complete"
  - "collision_blocks_factor"
  - "small_descent_stage_zero"
  - "small_descent_stage_one"
  - "all_stages_collide_not_descent"
  - "incomplete_list_needs_complete"
rust_oracle: "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
test_tiers:
  unit: null
  integration: "code/rust/checks/checks_g02/tests/test_lean_receipts.rs"
  e2e: null
  mutation: "code/rust/checks/checks_g09/tests/test_completion_relative_obstruction_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-163: Completion-Relative 2-Adic Obstruction and the Stagewise Moving-Witness Equivalence

## §1. Mathematical Statement

**Reading for presentations.** Here a thing is presented stage by stage: each stage map sends a state to a natural-number code, a coarser presentation of it. The node states two things about such stagewise presentations. First, a test for when one stage is enough: for a complete list of states, a defect `D` can be read from the stage code exactly when no two listed states share a code and differ in `D`; and `D` can be read from no stage exactly when every stage has such a colliding pair, so the witness of failure moves with the stage. Second, an example where every stage agrees and the whole does not: the thread `x n` solves `3 z + 1 = 0` modulo `2^n` at every stage and consecutive stages are compatible, yet no integer solves all stages. So stagewise sameness, or stagewise solvability, does not decide the matter on the original carrier. The object on which the compatible stages would name one solution, the 2-adic limit, is not constructed here; that completion is the unpaid price.

### 1.1 Context & Scope
This derivation manuscript records the formal statement, the Lean 4.33.0 correspondence, the executable checks and the falsification boundary for node `DER-163` (`LGGR-COMPLETION-RELATIVE-2ADIC-OBSTRUCTION-MOVING-WITNESS`), stage `06_wdp`, DAG layer `3_FINITE_OBSTRUCTION_AND_GAUGE`, bucket `DERIVED`, status detail `LEAN4_AND_PYTHON_VERIFIED`. It belongs to rung 5 (Presentation) of `docs/codex_spine.md`. The module has no imports. `RefinementFactorization.separated_fiber_refutes_factorization` (TFQ-0645) is the one-stage form of the collision direction; the Lean header says it is cited, not imported.

### 1.2 Formal Mathematical Statement
The node statement, as recorded in `dag/derivation_dag.json`:

> In lean4/WitnessedDifference/CompletionRelativeObstruction.lean (core-only reconstruction of LGGR@0b026fa:papers/040_lggr_iv_finite_presentations_completion_relative/lean4/core.lean finite_stage_identity, thread_compatibility, no_integral_global_solution, finite_stage_collision_iff, finite_notFinDesc_iff_collisions; layer structural obstruction): for the thread x n = -(sum_{k<n} (-2)^k) over Int, 3 * x n + 1 = (-2)^n (thread_identity, with x_eq_neg_sum tying the recursion to the sum); 2^n divides 3 * x n + 1 (stage_solvable) and 2^n divides x (n+1) - x n (stage_compatible); for every integer z some n has 2^n not dividing 3 z + 1 (no_integral_solution, since 3 z + 1 is nonzero and 2^n > n); the three together as the local-versus-global contrast (local_solvable_global_unsolvable). For a complete list xs of states, a default output y0 and a DecidableEq target, a defect D fails to factor through a stage map exactly when a pair of xs collides at that stage (stage_factors_iff, decoder built by search over xs); for stages i < m, D descends through no stage exactly when every stage has a collision (moving_witness_below), and the legacy form over every i : Nat (moving_witness_all). A collision blocks factorization on any carrier with no further hypothesis (collision_blocks_factor). Negative fixtures: the congruence 2^n | 3 z + 3 has the solution z = -1 (shifted_equation_has_solution); on the carrier Fin 4 with the complete list finStates (fin_states_complete, decided and used): one collision-free stage (small_descent_stage_zero), one colliding stage (small_descent_stage_one), all stages colliding so no finite descent (all_stages_collide_not_descent); and an incomplete list with no collision inside it but no factorization (incomplete_list_needs_complete). Differences from the source: a bounded-stage form is added; the thread-compatibility is stated as 2^n | x (n+1) - x n. Admissions: Lean core host, Int carrier, complete enumeration of states, default output y0, DecidableEq on the target, Nat-coded stages, stage bound by a given m. No minimum is claimed. OPEN/OWED: the 2-adic limit -1/3 and completion are not constructed; the general principle that local or completion solvability does not settle solvability on the original carrier is documentation, not carried.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Named hypotheses and free inputs**: The thread and the congruences live on `Int`. For the descent half: a complete enumeration `xs` with hypothesis `complete : ∀ s, s ∈ xs`; a default output `y0` used off the image of a stage; `DecidableEq` on the target type; stages coded as maps `X → Nat`; for the bounded form a given bound `m : Nat`.
- **Carrier Domain**: `Int` for the thread; arbitrary `X Y : Type` with a complete list of `X` for the descent statements; `Fin 4` with `finStates`, and `Nat` with the list `[0]`, for the fixtures.

### 1.4 Governing Obligation
Keep the 22 theorems of `WitnessedDifference.CompletionRelativeObstruction` (`lean4/WitnessedDifference/CompletionRelativeObstruction.lean`) checked by `code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs` against the receipt `dag/derivations/06_wdp_presentation/evidence/lean_receipts/wdp_completion_relative_obstruction_verification.json`, with every axiom dependency inside the receipt's allowed set (`Quot.sound`, `propext`), no `sorry` and no `Classical.choice`.

### 1.5 Claim Hygiene Scope
- **Kind of claim**: Structural obstruction, as named in the Lean header and the node statement: every finite stage is solvable and the stage solutions are compatible, yet no single integer solves all stages; and a defect descends through no stage exactly when every stage has a collision. The header states that the module is not a statement about the 2-adic limit, not an operational specification and not a performed witnessing.
- **What it supports**: `3 * x n + 1 = (-2)^n`; `2^n` divides `3 * x n + 1` and `x (n+1) - x n`; for every integer `z` some `2^n` does not divide `3 z + 1`; for a complete list, non-factorization through a stage if and only if a collision at that stage, with a decoder built by search over the list; the bounded and unbounded moving-witness equivalences; a collision blocks factorization on any carrier with no further hypothesis.
- **What it does not support**: The 2-adic limit `-1/3` and any completion, which are not constructed; the general principle that local-stage or completion solvability does not settle solvability on the original carrier, which the node statement calls documentation, not carried; the stage equivalences without a complete list (the fixture `incomplete_list_needs_complete` shows the hypothesis is needed).
- **Minimum or bound**: None is claimed (node statement: "No minimum is claimed"). `no_integral_solution` is an existence statement of a failing stage for each integer, with no bound on that stage stated.
- **Narrowest defensible claim**: The quoted statements hold in Lean core 4.33.0 with axioms inside `propext` and `Quot.sound`: the thread identities on `Int`, the three-part contrast `local_solvable_global_unsolvable`, and the stage equivalences for every complete list `xs`, default `y0` and `DecidableEq` target.
- **Next test needed**: The node statement lists as OPEN/OWED the 2-adic limit and completion. The completion side of rung 5 is recorded as owed in OWE-10 and OWE-47; this node has no DAG edge to either.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `WitnessedDifference.CompletionRelativeObstruction`
- **Source File**: `lean4/WitnessedDifference/CompletionRelativeObstruction.lean`
- **Verification Receipt**: `dag/derivations/06_wdp_presentation/evidence/lean_receipts/wdp_completion_relative_obstruction_verification.json` (`verified`: true; `theorems_checked`: 22; toolchain `leanprover/lean4:v4.33.0`; `source_sha256`: `d2c5087293025eb677055099af1f7089313644670890fab055615f0e3b40e80d`)
- **Direct imports recorded in the receipt**: none
- **Legacy source and differences**: LGGR at revision `0b026fac77076df047bcc77f2dfd6533d9e91f11`, `papers/040_lggr_iv_finite_presentations_completion_relative/lean4/core.lean`. Differences recorded in the Lean header: written from the statements, not a copy; a bounded-stage form `moving_witness_below` is added to the legacy form over every `i : Nat`; the thread compatibility is stated as `2^n | x (n+1) - x n`; `stage_collision_witness` is carried as `collision_blocks_factor`.

### 2.2 Primary Declarations & Theorems
Main statements, quoted from `lean4/WitnessedDifference/CompletionRelativeObstruction.lean`; theorem statements have their line breaks collapsed and stop before the proof, definitions and structures are as written:

```lean
def x : Nat → Int
  | 0 => 0
  | n + 1 => x n - (-2 : Int) ^ n
theorem thread_identity (n : Nat) : 3 * x n + 1 = (-2 : Int) ^ n
theorem stage_solvable (n : Nat) : (2 : Int) ^ n ∣ 3 * x n + 1
theorem stage_compatible (n : Nat) : (2 : Int) ^ n ∣ x (n + 1) - x n
theorem no_integral_solution (z : Int) : ∃ n : Nat, ¬ ((2 : Int) ^ n ∣ 3 * z + 1)
theorem local_solvable_global_unsolvable : (∀ n : Nat, ∃ w : Int, (2 : Int) ^ n ∣ 3 * w + 1) ∧ (∀ n : Nat, (2 : Int) ^ n ∣ x (n + 1) - x n) ∧ (∀ z : Int, ∃ n : Nat, ¬ ((2 : Int) ^ n ∣ 3 * z + 1))
def Factors {X Y : Type} (p : X → Nat) (D : X → Y) : Prop :=
  ∃ d : Nat → Y, ∀ s : X, D s = d (p s)
def DescBelow {X Y : Type} (m : Nat) (proj : Nat → X → Nat) (D : X → Y) : Prop :=
  ∃ i : Nat, i < m ∧ Factors (proj i) D
def FinDesc {X Y : Type} (proj : Nat → X → Nat) (D : X → Y) : Prop :=
  ∃ i : Nat, Factors (proj i) D
theorem stage_factors_iff {X Y : Type} [DecidableEq Y] (xs : List X) (y0 : Y) (p : X → Nat) (D : X → Y) (complete : ∀ s : X, s ∈ xs) : ¬ Factors p D ↔ ∃ a b : X, a ∈ xs ∧ b ∈ xs ∧ p a = p b ∧ D a ≠ D b
theorem moving_witness_below {X Y : Type} [DecidableEq Y] (xs : List X) (y0 : Y) (m : Nat) (proj : Nat → X → Nat) (D : X → Y) (complete : ∀ s : X, s ∈ xs) : ¬ DescBelow m proj D ↔ ∀ i : Nat, i < m → ∃ a b : X, a ∈ xs ∧ b ∈ xs ∧ proj i a = proj i b ∧ D a ≠ D b
theorem moving_witness_all {X Y : Type} [DecidableEq Y] (xs : List X) (y0 : Y) (proj : Nat → X → Nat) (D : X → Y) (complete : ∀ s : X, s ∈ xs) : ¬ FinDesc proj D ↔ ∀ i : Nat, ∃ a b : X, a ∈ xs ∧ b ∈ xs ∧ proj i a = proj i b ∧ D a ≠ D b
theorem collision_blocks_factor {X Y : Type} (p : X → Nat) (D : X → Y) (h : ∃ a b : X, p a = p b ∧ D a ≠ D b) : ¬ Factors p D
theorem shifted_equation_has_solution : ∃ z : Int, ∀ n : Nat, (2 : Int) ^ n ∣ 3 * z + 3
theorem all_stages_collide_not_descent : ¬ FinDesc (fun (_ : Nat) (s : Fin 4) => s.val / 2) (fun s : Fin 4 => s.val % 2)
theorem incomplete_list_needs_complete : (¬ ∃ a b : Nat, a ∈ [0] ∧ b ∈ [0] ∧ (fun _ : Nat => 0) a = (fun _ : Nat => 0) b ∧ (fun s : Nat => s) a ≠ (fun s : Nat => s) b) ∧ ¬ Factors (fun _ : Nat => 0) (fun s : Nat => s)
```

All 22 theorems bound to this node, with the axiom dependencies the receipt records for each:

- `x_eq_neg_sum`: `Quot.sound`, `propext`
- `thread_identity`: `Quot.sound`, `propext`
- `two_pow_dvd_neg_two_pow`: `propext`
- `stage_solvable`: `Quot.sound`, `propext`
- `stage_compatible`: `Quot.sound`, `propext`
- `no_integral_solution`: `Quot.sound`, `propext`
- `local_solvable_global_unsolvable`: `Quot.sound`, `propext`
- `shifted_equation_has_solution`: `Quot.sound`, `propext`
- `findIn_some`: no axioms
- `findIn_none`: `propext`
- `firstCol_some`: no axioms
- `firstCol_none`: `propext`
- `decode_agrees`: `propext`
- `stage_factors_iff`: `propext`
- `moving_witness_below`: `propext`
- `moving_witness_all`: `propext`
- `fin_states_complete`: `propext`
- `collision_blocks_factor`: no axioms
- `small_descent_stage_zero`: `Quot.sound`, `propext`
- `small_descent_stage_one`: `propext`
- `all_stages_collide_not_descent`: `propext`
- `incomplete_list_needs_complete`: `propext`

### 2.3 Axiom Audit & Proof Tactics
The receipt `dag/derivations/06_wdp_presentation/evidence/lean_receipts/wdp_completion_relative_obstruction_verification.json` records the axiom dependencies of each theorem under Lean core 4.33.0, no Mathlib. Tally over the 22 theorems: Quot.sound, propext: 8; none: 3; propext: 11. Allowed set in the receipt: `Quot.sound`, `propext`. No theorem depends on `sorryAx` or `Classical.choice`. The argument recorded for `no_integral_solution` is that `3 z + 1` is nonzero and `2^n > n`. The decoder `decode` of `stage_factors_iff` is built by search over the complete list.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Rust Oracle / Check Program**: `code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs` (builds the scoped Lean module and takes the census of each theorem's axiom dependencies; it is the first entry of this node's `python_checks`)
- **Second registered check**: `code/rust/checks/checks_g09/tests/test_completion_relative_obstruction_mutations.rs` (statement mutations of the Lean source that must fail to compile; gated by `OMEGA_TEST_LEAN_MUTATIONS=1`)
- **Rust Kernel Workspace**: none bound to this node in the DAG record.
- **Separate model of the mathematics**: the Rust kernels listed in the node's `artifacts.rust_modules` (finite checks only); the two checks above act on the Lean source.

### 3.2 Algorithmic Complexity
No complexity statement is made. `decode`, `findIn` and `firstCol` are searches over the supplied list `xs`; the module states their correctness (`decode_agrees`, `findIn_some`, `findIn_none`, `firstCol_some`, `firstCol_none`) and no step count.

### 3.3 Exact Arithmetic & Refusal Semantics
Integer arithmetic on `Int` and `Nat` is exact. Off the image of a stage the decoder returns the supplied default `y0`; this is a stated admission, not a refusal.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
The node would be falsified by a Lean core derivation of `False` from the stated hypotheses, by a receipt whose `source_sha256` no longer matches `lean4/WitnessedDifference/CompletionRelativeObstruction.lean`, by an axiom outside `propext` and `Quot.sound` appearing in the census, or by one of the mutations of §4.2 compiling. An integer `z` with `2^n | 3 z + 1` for every `n` would contradict `no_integral_solution`.

### 4.2 Concrete Negative Controls & Countermodels
- `shifted_equation_has_solution`: the congruence `2^n | 3 z + 3` has the solution `z = -1` at every stage, so the obstruction is specific to `3 z + 1`.
- `small_descent_stage_zero` (a collision-free stage, with factorization), `small_descent_stage_one` (a colliding stage) and `all_stages_collide_not_descent` on `Fin 4` with the complete list `finStates` (`fin_states_complete`).
- `incomplete_list_needs_complete`: a list with no collision inside it and no factorization, so completeness of the list is needed.
- Statement mutations in `code/rust/checks/checks_g09/tests/test_completion_relative_obstruction_mutations.rs`, each of which must fail to compile: `M1_thread_sign_flipped`, `M2_identity_constant`, `M3_solvable_wrong_equation`, `M4_compat_wrong_modulus`, `M5_no_solution_for_shifted`, `M6_shifted_fixture_wrong`, `M7_stage_iff_wrong_direction`, `M8_below_off_by_one`, `M9_stage_one_fixture_no_disagreement`, `M10_collision_blocks_wrong_conclusion`, `M11_fin_list_incomplete`, `M12_incomplete_fixture_complete`, `M13_stage_zero_not_identity`, `M14_all_exists_instead_of_forall`, `M15_contrast_wrong_conjunct`, `M16_geosum_base`, `M17_collision_blocks_drops_neq`.

### 4.3 Test Suite Integration
- **Unit Tier**: none bound to this node.
- **Integration Tier**: `code/rust/checks/checks_g02/tests/test_lean_receipts.rs` (every registered receipt matches its Lean source hash and schema; this module is registered in `code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs`).
- **End-to-End Tier**: none bound to this node.
- **Mutation Tier**: `code/rust/checks/checks_g09/tests/test_completion_relative_obstruction_mutations.rs`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `TFQ-0645`
- **Downstream Children**: none

Edges as recorded in `dag/derivation_dag.json`:

- from `OWE-01` (requires_admission; OWED; Constructive Type-Theoretic Host Substrate (S0)): Lean 4.33 core is the host logic.
- from `TFQ-0645` (extends_to; DERIVED; Wdp Gb20 Refinement Factorization Kernel Condition): sits beside RefinementFactorization without importing it; stage_factors_iff and moving_witness_below add the iff with a constructed decoder over a complete list, and the 2-adic thread gives a compatible family with no global solution
