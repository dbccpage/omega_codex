---
id: "DER-176"
code: "FTC-DYADIC-CHARACTER-SUM-STABILIZATION"
title: "ftc_dyadic_character_sum_stabilization"
stage: "08_finite_to_continuum"
status: "DERIVED"
uuid: "9af92a66-f2d0-54fe-8e71-0ad8ab8214b1"
parents:
  - "OWE-01"
  - "DER-175"
children:
  - "OWE-48"
  - "OWE-49"
ledger_rows:
  - "N23"
  - "OQ-05"
lean_module: "FiniteToContinuum.DyadicCharacterStabilization"
lean_theorems:
  - "one_mul"
  - "pow_add"
  - "one_pow"
  - "pow_mul"
  - "pow_mod"
  - "expo_lt"
  - "expo_zero_iff"
  - "freq_trivial_iff"
  - "freq_sum_nonmultiple"
  - "freq_sum_multiple"
  - "alias_free"
  - "normalized_alias_free"
  - "level_bound"
  - "dyadic_stabilization"
  - "dyadic_normalized_stabilization"
  - "dyadic_stabilization_from_abs"
  - "add_four"
  - "sum_add"
  - "sum_zero"
  - "poly_sum"
  - "dyadic_polynomial_stabilization"
  - "dyadic_polynomial_normalized"
  - "neg_one_primitive"
  - "no_integer_fourth_root"
  - "fourth_root_of_dyadic"
  - "no_integer_dyadic_root"
  - "int_level_one_sums"
rust_oracle: "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
test_tiers:
  unit: null
  integration: "code/rust/checks/checks_g02/tests/test_lean_receipts.rs"
  e2e: null
  mutation: "code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-176: Normalized Character Sums Equal [k = 0] at Every Level Above the Frequency, Given Primitive Roots of Unity

## §1. Mathematical Statement

**Reading for presentations.** An integer frequency `k` is presented at dyadic level `n` by the character `x ↦ ζ^(e x)` of Z/2^n, with `ζ` a primitive `2^n`-th root and `e = k mod 2^n`. This node states that the normalized sum of that character is the same at every level above the frequency: for `2^n > |k|` it is 1 when `k = 0` and 0 otherwise. So the presentations of one frequency at different levels agree on this readout from the first such level on, and the readout decides whether the frequency is zero. Below that level two frequencies that differ by a multiple of `2^n` have the same presentation; the character is trivial exactly when `2^n` divides `k`. The price is carried as hypotheses: a primitive `2^n`-th root at each level and an inverse of `2^n` ones. Over the integers no level `n ≥ 2` has such a root, so no scalar ring of the repository supplies the family (owed, OWE-49), and reading the stable value as an integral over the circle is owed separately (OWE-48).

### 1.1 Context & Scope
This derivation manuscript records the formal statement, the Lean 4.33.0 correspondence, the executable checks and the falsification boundary for node `DER-176` (`FTC-DYADIC-CHARACTER-SUM-STABILIZATION`), stage `08_finite_to_continuum`, DAG layer `6_WDP_CANONICAL_REPLAY_AND_BRIDGE`, bucket `DERIVED`, status detail `LEAN4_AND_PYTHON_VERIFIED`. It belongs to rung 5 (Presentation) of `../08_spine/codex_spine.md`. The module imports `FiniteToContinuum.CharacterOrthogonality` (DER-175) and uses its `Scalars`, `NoZeroDivisors`, `sumTo` and `nontrivial_sum_zero`.

### 1.2 Formal Mathematical Statement
The node statement, as recorded in `dag/derivation_dag.json`:

> In ../../../fm/lean/Math/FiniteToContinuum/DyadicCharacterStabilization.lean (port, with new statements, of the finite part of atlas/archive/030_finite_to_continuum/lean4/circle_haar.lean and of sections 1 and 2 of atlas/finite_to_continuum/code/continuous_haar_limit.py, whose discrete_sum_at_level returns the indicator by definition and evaluates no character). Given Scalars without zero divisors and zeta with zeta^N = 1 and zeta^j different from 1 for 0 < j < N (structure PrimitiveRoot), the character of an integer frequency k is x -> zeta^(e x) with e = k mod N (pow, one_mul, pow_add, one_pow, pow_mul, pow_mod, expo_lt, expo_zero_iff); it is trivial exactly when N divides k (freq_trivial_iff, the legacy circleCharacter_trivial_iff); its sum over Z/N is zero when N does not divide k and N copies of 1 when it does (freq_sum_nonmultiple, freq_sum_multiple); for |k| < N the sum is N ones at k = 0 and zero otherwise (alias_free), and normalized by an inverse of N ones it is [k = 0], a value that does not depend on N (normalized_alias_free, the finite form of the legacy finiteCircleAverage_eq). With a primitive 2^n-th root at each level (structure DyadicRoots, one root per level, no compatibility between levels assumed) and an inverse of 2^n ones, the normalized level-n sum is [k = 0] at every level with 2^n > |k|, so it is constant from the first such level on (dyadic_normalized_stabilization); unnormalized, the sum is zero for k different from 0 and 2^n ones for k = 0 (level_bound, dyadic_stabilization, dyadic_stabilization_from_abs). Every finite Laurent polynomial with coefficients in the scalars sums at such a level to its constant coefficient times 2^n ones, and normalized to its constant coefficient (add_four, sum_add, sum_zero, poly_sum, dyadic_polynomial_stabilization, dyadic_polynomial_normalized, the legacy polynomial_haar_limit in finite form). A primitive 2^(m+2)-th root gives a primitive fourth root (fourth_root_of_dyadic); over the integers -1 is a primitive square root and no level n >= 2 has a primitive 2^n-th root (neg_one_primitive, no_integer_fourth_root, no_integer_dyadic_root, int_level_one_sums), so no scalar ring of the repository instantiates DyadicRoots. Admissions: S0_lean_core_host; the primitive roots and inverses are hypotheses. OPEN/OWED, not carried: one scalar ring with a compatible primitive 2^n-th root for every n (OWED OWE-49); the identification of the normalized value with the Haar integral on the circle (OWED OWE-48).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Named hypotheses and free inputs**: `NoZeroDivisors S`; a `PrimitiveRoot S N ζ` (fields `pos`, `period`, `primitive`) at the level in use; for the tower a `DyadicRoots S ζ`, one root per level with no compatibility between levels assumed; in the normalized forms an element `inv` with `inv * (2^n ones) = 1`; the bound `|k| < 2^n` (or `|k| ≤ n`).
- **Carrier Domain**: An arbitrary `R : Type` with `Scalars R`; integer frequencies `k : Int`; finite Laurent polynomials as lists `List (Int × R)`; the fixture carrier `Int` (`intScalars`).

### 1.4 Governing Obligation
Keep the 27 theorems of `FiniteToContinuum.DyadicCharacterStabilization` (`../../../fm/lean/Math/FiniteToContinuum/DyadicCharacterStabilization.lean`) checked by `code/rust/checks/checks_g02/bin/check_primitive_difference.rs` against the receipt `dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_dyadic_character_stabilization_verification.json`, with every axiom dependency inside the receipt's allowed set (`Quot.sound`, `propext`), no `sorry` and no `Classical.choice`.

### 1.5 Claim Hygiene Scope
- **Kind of claim**: The node record and the Lean header do not name one of the four kinds (formal distinction, structural obstruction, operational specification, performed witnessing). Read by content, and this is a reading of this manuscript and not a recorded label: formal distinction (identities for character sums along a tower of supplied roots), with a structural obstruction in the fixture `no_integer_dyadic_root`: the integers carry no primitive `2^n`-th root for `n ≥ 2`. It is not an operational specification and not a performed witnessing. The DAG gives it `evidence_class` `FORMALLY_CORRESPONDENT`.
- **What it supports**: Triviality of the frequency character if and only if `N` divides `k`; its sum is zero when `N` does not divide `k` and `N` ones when it does; no aliasing for `|k| < N`; the normalized value `[k = 0]`; the same along `DyadicRoots` at every level with `2^n > |k|`; finite Laurent polynomials sum to the constant coefficient times `2^n` ones, and normalized to the constant coefficient; a primitive `2^(m+2)`-th root yields a primitive fourth root; the integer fixtures.
- **What it does not support**: The existence, in one scalar ring, of a primitive `2^n`-th root for every `n`, and its compatibility `ζ(n+1)^2 = ζ(n)` (owed, OWE-49); the identification of the normalized value with the Haar integral on the circle (owed, OWE-48); any limit statement, since stabilization here is equality from a level on, with no limit object.
- **Minimum or bound**: None is claimed. `level_bound` (`|k| ≤ n` gives `|k| < 2^n`) is a sufficient level, not stated to be the least.
- **Narrowest defensible claim**: For every `Scalars R` without zero divisors and every supplied family of primitive roots, the quoted identities hold in Lean core 4.33.0 with axioms inside `propext` and `Quot.sound`; over `Int`, `-1` is a primitive square root and no primitive `2^(m+2)`-th root exists.
- **Next test needed**: An instance of `DyadicRoots` in an exact scalar ring (OWE-49). Until then every statement along the tower is conditional on its root hypotheses, and the repository has no model of them beyond level 1.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `FiniteToContinuum.DyadicCharacterStabilization`
- **Source File**: `../../../fm/lean/Math/FiniteToContinuum/DyadicCharacterStabilization.lean`
- **Verification Receipt**: `dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_dyadic_character_stabilization_verification.json` (`verified`: true; `theorems_checked`: 27; toolchain `leanprover/lean4:v4.33.0`; `source_sha256`: `a721ca140b6ed3fe6b8c7621db16ad380568e182a226144ed3ba4c39b9c54699`)
- **Direct imports recorded in the receipt**: `../../../fm/lean/Math/FiniteToContinuum/CharacterOrthogonality.lean`
- **Legacy source and differences**: Per the node statement and the Lean header, a port with new statements of the finite part of `atlas/archive/030_finite_to_continuum/lean4/circle_haar.lean` (`circleCharacter_trivial_iff`, `finiteCircleAverage_eq`, `finiteCircleAverage_eq_haar`, `dyadic_character_haar_limit`, `polynomial_haar_limit`) and of sections 1 and 2 of `code/continuous_haar_limit.py`, whose `discrete_sum_at_level` returns the indicator by definition and evaluates no character. Here a character sum is computed. The legacy Lean file is present in this checkout and uses Mathlib; it is not built here. `continuous_haar_limit.py` is not present in this checkout.

### 2.2 Primary Declarations & Theorems
Main statements, quoted from `../../../fm/lean/Math/FiniteToContinuum/DyadicCharacterStabilization.lean` (inside `variable {R : Type} (S : Scalars R)`, with `CharacterOrthogonality` opened); theorem statements have their line breaks collapsed and stop before the proof, definitions and structures are as written:

```lean
structure PrimitiveRoot (N : Nat) (ζ : R) : Prop where
  pos : 0 < N
  period : pow S ζ N = S.one
  primitive : ∀ j, 0 < j → j < N → pow S ζ j ≠ S.one
structure DyadicRoots (ζ : Nat → R) : Prop where
  root : ∀ n, PrimitiveRoot S (2 ^ n) (ζ n)
theorem freq_trivial_iff {N : Nat} {ζ : R} (h : PrimitiveRoot S N ζ) (k : Int) : (∀ x, (freqChar S h k).χ x = S.one) ↔ (N : Int) ∣ k
theorem freq_sum_nonmultiple (hz : NoZeroDivisors S) {N : Nat} {ζ : R} (h : PrimitiveRoot S N ζ) (k : Int) (hk : ¬ (N : Int) ∣ k) : sumTo S (freqChar S h k).χ N = S.zero
theorem freq_sum_multiple {N : Nat} {ζ : R} (h : PrimitiveRoot S N ζ) (k : Int) (hk : (N : Int) ∣ k) : sumTo S (freqChar S h k).χ N = sumTo S (fun _ => S.one) N
theorem alias_free (hz : NoZeroDivisors S) {N : Nat} {ζ : R} (h : PrimitiveRoot S N ζ) (k : Int) (hb : k.natAbs < N) : sumTo S (freqChar S h k).χ N = (if k = 0 then sumTo S (fun _ => S.one) N else S.zero)
theorem normalized_alias_free (hz : NoZeroDivisors S) {N : Nat} {ζ : R} (h : PrimitiveRoot S N ζ) (k : Int) (hb : k.natAbs < N) (inv : R) (hinv : S.mul inv (sumTo S (fun _ => S.one) N) = S.one) : S.mul inv (sumTo S (freqChar S h k).χ N) = (if k = 0 then S.one else S.zero)
theorem dyadic_stabilization (hz : NoZeroDivisors S) {ζ : Nat → R} (hr : DyadicRoots S ζ) (k : Int) (n : Nat) (hb : k.natAbs < 2 ^ n) : sumTo S (freqChar S (hr.root n) k).χ (2 ^ n) = (if k = 0 then sumTo S (fun _ => S.one) (2 ^ n) else S.zero)
theorem dyadic_normalized_stabilization (hz : NoZeroDivisors S) {ζ : Nat → R} (hr : DyadicRoots S ζ) (k : Int) (n : Nat) (hb : k.natAbs < 2 ^ n) (inv : R) (hinv : S.mul inv (sumTo S (fun _ => S.one) (2 ^ n)) = S.one) : S.mul inv (sumTo S (freqChar S (hr.root n) k).χ (2 ^ n)) = (if k = 0 then S.one else S.zero)
theorem dyadic_polynomial_stabilization (hz : NoZeroDivisors S) {ζ : Nat → R} (hr : DyadicRoots S ζ) (ts : List (Int × R)) (n : Nat) (hb : ∀ t ∈ ts, t.1.natAbs < 2 ^ n) : sumTo S (polyAt S (hr.root n) ts) (2 ^ n) = S.mul (constCoeff S ts) (sumTo S (fun _ => S.one) (2 ^ n))
theorem dyadic_polynomial_normalized (hz : NoZeroDivisors S) {ζ : Nat → R} (hr : DyadicRoots S ζ) (ts : List (Int × R)) (n : Nat) (hb : ∀ t ∈ ts, t.1.natAbs < 2 ^ n) (inv : R) (hinv : S.mul inv (sumTo S (fun _ => S.one) (2 ^ n)) = S.one) : S.mul inv (sumTo S (polyAt S (hr.root n) ts) (2 ^ n)) = constCoeff S ts
theorem neg_one_primitive : PrimitiveRoot intScalars 2 (-1)
theorem no_integer_fourth_root (z : Int) : ¬ PrimitiveRoot intScalars 4 z
theorem fourth_root_of_dyadic {ζ : R} (m : Nat) (h : PrimitiveRoot S (2 ^ (m + 2)) ζ) : PrimitiveRoot S 4 (pow S ζ (2 ^ m))
theorem no_integer_dyadic_root (m : Nat) (z : Int) : ¬ PrimitiveRoot intScalars (2 ^ (m + 2)) z
theorem int_level_one_sums : sumTo intScalars (freqChar intScalars neg_one_primitive 1).χ 2 = 0 ∧ sumTo intScalars (freqChar intScalars neg_one_primitive 0).χ 2 = 2
```

All 27 theorems bound to this node, with the axiom dependencies the receipt records for each:

- `one_mul`: no axioms
- `pow_add`: `propext`
- `one_pow`: `propext`
- `pow_mul`: `propext`
- `pow_mod`: `propext`
- `expo_lt`: `Quot.sound`, `propext`
- `expo_zero_iff`: `Quot.sound`, `propext`
- `freq_trivial_iff`: `Quot.sound`, `propext`
- `freq_sum_nonmultiple`: `Quot.sound`, `propext`
- `freq_sum_multiple`: `Quot.sound`, `propext`
- `alias_free`: `Quot.sound`, `propext`
- `normalized_alias_free`: `Quot.sound`, `propext`
- `level_bound`: no axioms
- `dyadic_stabilization`: `Quot.sound`, `propext`
- `dyadic_normalized_stabilization`: `Quot.sound`, `propext`
- `dyadic_stabilization_from_abs`: `Quot.sound`, `propext`
- `add_four`: no axioms
- `sum_add`: `propext`
- `sum_zero`: `propext`
- `poly_sum`: `Quot.sound`, `propext`
- `dyadic_polynomial_stabilization`: `Quot.sound`, `propext`
- `dyadic_polynomial_normalized`: `Quot.sound`, `propext`
- `neg_one_primitive`: `Quot.sound`, `propext`
- `no_integer_fourth_root`: `propext`
- `fourth_root_of_dyadic`: `propext`
- `no_integer_dyadic_root`: `propext`
- `int_level_one_sums`: `Quot.sound`, `propext`

### 2.3 Axiom Audit & Proof Tactics
The receipt `dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_dyadic_character_stabilization_verification.json` records the axiom dependencies of each theorem under Lean core 4.33.0, no Mathlib. Tally over the 27 theorems: Quot.sound, propext: 15; none: 3; propext: 9. Allowed set in the receipt: `Quot.sound`, `propext`. No theorem depends on `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Rust Oracle / Check Program**: `code/rust/checks/checks_g02/bin/check_primitive_difference.rs` (builds the scoped Lean module and takes the census of each theorem's axiom dependencies; it is the first entry of this node's `python_checks`)
- **Second registered check**: `code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs` (statement mutations of the Lean source that must fail to compile; gated by `OMEGA_TEST_LEAN_MUTATIONS=1`)
- **Rust Kernel Workspace**: none bound to this node in the DAG record.
- **Separate model of the mathematics**: the Rust kernels listed in the node's `artifacts.rust_modules` (finite checks only); the two checks above act on the Lean source.

### 3.2 Algorithmic Complexity
No complexity statement is made. The sums are recursions of length `2^n`; the theorems give their values in closed form for every level satisfying the bound.

### 3.3 Exact Arithmetic & Refusal Semantics
All scalar arithmetic is through the `Scalars` fields or exact `Int` arithmetic. No floating point enters and no limit is taken. There is no refusal path; a level with `2^n ≤ |k|` is outside the hypotheses of the alias-free statements.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
The node would be falsified by a Lean core derivation of `False` from the stated hypotheses, by a receipt whose `source_sha256` no longer matches `../../../fm/lean/Math/FiniteToContinuum/DyadicCharacterStabilization.lean`, by an axiom outside `propext` and `Quot.sound` appearing in the census, or by one of the mutations of §4.2 compiling. An integer `z` with `PrimitiveRoot intScalars (2^(m+2)) z` would contradict `no_integer_dyadic_root`.

### 4.2 Concrete Negative Controls & Countermodels
- `no_integer_fourth_root` and `no_integer_dyadic_root`: over `Int` there is no primitive fourth root and no primitive `2^(m+2)`-th root, so the hypotheses of the tower statements are not met by the integers.
- `neg_one_primitive` and `int_level_one_sums`: at level 1 over `Int` the root `-1` exists and the sums are 0 for `k = 1` and 2 for `k = 0`.
- Statement mutations in `code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs` for this module, each of which must fail to compile: `S1_alias_at_modulus`, `S2_dyadic_alias_at_modulus`, `S3_constant_coefficient_at_one`, `S4_integer_fourth_root`, `S5_trivial_sum_one`, `S6_normalized_swapped`, `S7_trivial_iff_double_period`, `S8_no_integer_square_root`, `S9_poly_sum_without_coefficient`, `S10_normalized_polynomial_is_one`.

### 4.3 Test Suite Integration
- **Unit Tier**: none bound to this node.
- **Integration Tier**: `code/rust/checks/checks_g02/tests/test_lean_receipts.rs` (every registered receipt matches its Lean source hash and schema; this module is registered in `code/rust/checks/checks_g02/bin/check_primitive_difference.rs`).
- **End-to-End Tier**: none bound to this node.
- **Mutation Tier**: `code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`, `DER-175`
- **Downstream Children**: `OWE-48`, `OWE-49`

Edges as recorded in `dag/derivation_dag.json`:

- from `OWE-01` (requires_admission; OWED; Constructive Type-Theoretic Host Substrate (S0)): Lean 4.33 core is the host logic (S0_lean_core_host).
- from `DER-175` (derives; DERIVED; Exact Character Orthogonality over Scalars without Zero Divisors, with a Group-Ring Negative Control): imports CharacterOrthogonality and uses Scalars, NoZeroDivisors, sumTo and nontrivial_sum_zero
- to `OWE-48` (motivates_bridge; OWED; Circle Dual U(1) and the Haar Integral of Characters, Integral of e_k Equal to [k = 0]): the normalized dyadic sums take the value [k = 0] owed as the Haar integral
- to `OWE-49` (motivates_bridge; OWED; A Scalar Ring with a Primitive 2^n-th Root of Unity for Every n): the primitive root at each level is a hypothesis of every statement
