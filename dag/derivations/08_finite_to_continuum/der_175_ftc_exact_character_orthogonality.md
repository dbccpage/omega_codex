---
id: "DER-175"
code: "FTC-EXACT-CHARACTER-ORTHOGONALITY"
title: "ftc_exact_character_orthogonality"
stage: "08_finite_to_continuum"
status: "DERIVED"
uuid: "bbf0f423-5ec5-5ed9-93a9-a3ab6e0bd834"
parents:
  - "OWE-01"
children:
  - "DER-176"
  - "IMG-03"
  - "OWE-48"
ledger_rows:
  - "N23"
  - "N30"
  - "N31"
lean_module: "FiniteToContinuum.CharacterOrthogonality"
lean_theorems:
  - "zero_add"
  - "add_right_cancel"
  - "mul_zero"
  - "neg_unique"
  - "mul_neg_one"
  - "shift_sum"
  - "periodic_shift"
  - "mul_sum"
  - "translate"
  - "nontrivial_sum_zero"
  - "trivial_sum"
  - "normalized_trivial"
  - "normalized_nontrivial"
  - "int_no_zero_divisors"
  - "sign_character_sum_zero"
  - "gaussian_z4_sums"
  - "group_ring_cancellation_fails"
rust_oracle: "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
test_tiers:
  unit: null
  integration: "code/rust/checks/checks_g02/tests/test_lean_receipts.rs"
  e2e: null
  mutation: "code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-175: Exact Character Orthogonality over Scalars without Zero Divisors, with a Group-Ring Negative Control

## §1. Mathematical Statement

**Reading for presentations.** A character of Z/N presents the group inside a scalar ring. This node states that one readout, the sum of the character over a period, tells the trivial presentation from every other one: a character with a single value different from 1 sums to zero, and the trivial character sums to `N` copies of 1. So whether a character is the trivial one is decided by its sum, and after normalizing by an inverse of `N` ones the two cases read 1 and 0. The price is the premise that the scalars have no zero divisors. The group ring Z[C2] satisfies every ring law used, has zero divisors, and its character `x ↦ g^x` is nontrivial with nonzero sum `1 + g`, so without that premise the readout does not separate. The inverse of `N` ones is a second supplied input, used only in the normalized form.

### 1.1 Context & Scope
This derivation manuscript records the formal statement, the Lean 4.33.0 correspondence, the executable checks and the falsification boundary for node `DER-175` (`FTC-EXACT-CHARACTER-ORTHOGONALITY`), stage `08_finite_to_continuum`, DAG layer `3_FINITE_OBSTRUCTION_AND_GAUGE`, bucket `DERIVED`, status detail `LEAN4_AND_PYTHON_VERIFIED`. It belongs to rung 5 (Presentation) of `../08_spine/codex_spine.md`. The module has no imports. `Scalars` is a structure whose fields are the commutative ring laws; nothing is an axiom. `NoZeroDivisors` is a separate named premise.

### 1.2 Formal Mathematical Statement
The node statement, as recorded in `dag/derivation_dag.json`:

> In ../../../fm/lean/Math/FiniteToContinuum/CharacterOrthogonality.lean (core-only port, for Z/N, of the three lemmas of atlas/finite_to_continuum/lean4/CharacterOrthogonality.lean, which state them for any finite abelian group with Mathlib and Classical.propDecidable; the field there is replaced by Scalars, a structure whose fields are the commutative ring laws, and the absence of zero divisors is the separate premise NoZeroDivisors). A character of Z/N is chi : Nat -> R with chi 0 = 1, chi (x+y) = chi x chi y and chi N = 1; sumTo f N = f 0 + ... + f (N-1). Ring consequences zero_add, add_right_cancel, mul_zero, neg_unique, mul_neg_one, shift_sum, periodic_shift, mul_sum; translation invariance of the character sum (translate); a character with one value different from 1 sums to zero, the step that uses NoZeroDivisors (nontrivial_sum_zero); the trivial character sums to N copies of 1 (trivial_sum); the legacy single statement with an if, split in two: with an inverse of N ones the trivial sum normalizes to 1, and a nontrivial sum is zero after any scaling (normalized_trivial, normalized_nontrivial). Fixtures: the integers form Scalars without zero divisors (int_no_zero_divisors) and the sign character of Z/2 sums to zero, an application of nontrivial_sum_zero (sign_character_sum_zero); over the Gaussian integers the characters x -> i^(k x) of Z/4 sum to 4, 0, 0, 0, a direct computation on Gaussian-integer pairs, not an instance of Scalars (gaussian_z4_sums). Negative control: the group ring Z[C2] satisfies every Scalars law, has zero divisors, and its character x -> g^x has chi 1 different from 1 and sum 1 + g different from 0 (group_ring_cancellation_fails), so the cancellation needs the premise. Admissions: S0_lean_core_host; the ring laws and NoZeroDivisors are hypotheses of each statement, not axioms. OPEN/OWED, not carried: finite abelian groups other than Z/N; the pairwise form sum chi_k conj(chi_m) = N [k = m]; the normalized sum as an integral over the circle (OWED OWE-48).

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Named hypotheses and free inputs**: The ring laws (fields of `Scalars`) and `NoZeroDivisors S` are hypotheses of the statements that use them. A `Character S N` has fields `χ`, `map_zero`, `map_add`, `period`. In `normalized_trivial` an element `inv` with `inv * (N ones) = 1` is supplied.
- **Carrier Domain**: An arbitrary `R : Type` with a `Scalars R` structure; fixtures on `Int` (`intScalars`), on Gaussian-integer pairs `Int × Int` with `gmul` (a direct computation, not an instance of `Scalars`), and on the group ring Z[C2] as `Int × Int` with `grmul` (`groupRing`).

### 1.4 Governing Obligation
Keep the 17 theorems of `FiniteToContinuum.CharacterOrthogonality` (`../../../fm/lean/Math/FiniteToContinuum/CharacterOrthogonality.lean`) checked by `code/rust/checks/checks_g02/bin/check_primitive_difference.rs` against the receipt `dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_character_orthogonality_verification.json`, with every axiom dependency inside the receipt's allowed set (`Quot.sound`, `propext`), no `sorry` and no `Classical.choice`.

### 1.5 Claim Hygiene Scope
- **Kind of claim**: The node record and the Lean header do not name one of the four kinds (formal distinction, structural obstruction, operational specification, performed witnessing). Read by content, and this is a reading of this manuscript and not a recorded label: formal distinction (an exact identity for character sums over declared scalars), with a negative control showing that the no-zero-divisor premise is needed. It is not an operational specification and not a performed witnessing. The DAG gives it `evidence_class` `FORMALLY_CORRESPONDENT`.
- **What it supports**: Translation invariance of the character sum; a character with one value different from 1 sums to zero under `NoZeroDivisors`; the trivial character sums to `N` ones; the two normalized forms; the integer and Gaussian fixtures; the group-ring negative control.
- **What it does not support**: Finite abelian groups other than Z/N; the pairwise form `sum χ_k conj(χ_m) = N [k = m]`, which the Lean header says follows for the product character but is not stated; the normalized sum as an integral over the circle (owed, OWE-48).
- **Minimum or bound**: None is claimed.
- **Narrowest defensible claim**: For every `Scalars R` and `Character S N` the quoted equalities hold in Lean core 4.33.0, `nontrivial_sum_zero` and `normalized_nontrivial` under `NoZeroDivisors S`; the four fixture statements hold as stated.
- **Next test needed**: The items the node statement lists as not carried: other finite abelian groups, the pairwise form, and the identification with an integral on the circle (OWE-48).

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `FiniteToContinuum.CharacterOrthogonality`
- **Source File**: `../../../fm/lean/Math/FiniteToContinuum/CharacterOrthogonality.lean`
- **Verification Receipt**: `dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_character_orthogonality_verification.json` (`verified`: true; `theorems_checked`: 17; toolchain `leanprover/lean4:v4.33.0`; `source_sha256`: `9c391456497d046fa2b7c73045c5724778d7319a406e5e45dfc2c2af2bf5758c`)
- **Direct imports recorded in the receipt**: none
- **Legacy source and differences**: Per the node statement and the Lean header, a core-only port, for Z/N, of the three lemmas of `atlas/finite_to_continuum/lean4/CharacterOrthogonality.lean`, which state them for any finite abelian group with Mathlib and `Classical.propDecidable`. The field there is replaced by `Scalars`, and the legacy single statement with an `if` is split in two. That legacy file is not present at this path in this checkout, so the comparison is taken from the node statement and the Lean header.

### 2.2 Primary Declarations & Theorems
Main statements, quoted from `../../../fm/lean/Math/FiniteToContinuum/CharacterOrthogonality.lean` (inside `variable {R : Type} (S : Scalars R)`); theorem statements have their line breaks collapsed and stop before the proof, definitions and structures are as written:

```lean
def NoZeroDivisors : Prop := ∀ a b, S.mul a b = S.zero → a = S.zero ∨ b = S.zero
structure Character (N : Nat) where
  χ : Nat → R
  map_zero : χ 0 = S.one
  map_add : ∀ x y, χ (x + y) = S.mul (χ x) (χ y)
  period : χ N = S.one
theorem translate (N : Nat) (c : Character S N) (y : Nat) : sumTo S (fun x => c.χ (x + y)) N = sumTo S c.χ N
theorem nontrivial_sum_zero (hz : NoZeroDivisors S) (N : Nat) (c : Character S N) (y : Nat) (hy : c.χ y ≠ S.one) : sumTo S c.χ N = S.zero
theorem trivial_sum (N : Nat) (c : Character S N) (h : ∀ x, c.χ x = S.one) : sumTo S c.χ N = sumTo S (fun _ => S.one) N
theorem normalized_trivial (N : Nat) (c : Character S N) (h : ∀ x, c.χ x = S.one) (inv : R) (hinv : S.mul inv (sumTo S (fun _ => S.one) N) = S.one) : S.mul inv (sumTo S c.χ N) = S.one
theorem normalized_nontrivial (hz : NoZeroDivisors S) (N : Nat) (c : Character S N) (y : Nat) (hy : c.χ y ≠ S.one) (inv : R) : S.mul inv (sumTo S c.χ N) = S.zero
theorem int_no_zero_divisors : NoZeroDivisors intScalars
theorem sign_character_sum_zero : sumTo intScalars signChar.χ 2 = 0
theorem gaussian_z4_sums : gsum (fun x => gpow (0, 1) (0 * x)) 4 = (4, 0) ∧ gsum (fun x => gpow (0, 1) (1 * x)) 4 = (0, 0) ∧ gsum (fun x => gpow (0, 1) (2 * x)) 4 = (0, 0) ∧ gsum (fun x => gpow (0, 1) (3 * x)) 4 = (0, 0)
theorem group_ring_cancellation_fails : regularChar.χ 1 ≠ groupRing.one ∧ sumTo groupRing regularChar.χ 2 ≠ groupRing.zero ∧ groupRing.mul (1, -1) (1, 1) = groupRing.zero ∧ ¬ NoZeroDivisors groupRing
```

All 17 theorems bound to this node, with the axiom dependencies the receipt records for each:

- `zero_add`: no axioms
- `add_right_cancel`: no axioms
- `mul_zero`: no axioms
- `neg_unique`: no axioms
- `mul_neg_one`: no axioms
- `shift_sum`: no axioms
- `periodic_shift`: no axioms
- `mul_sum`: no axioms
- `translate`: `Quot.sound`
- `nontrivial_sum_zero`: `Quot.sound`
- `trivial_sum`: `Quot.sound`
- `normalized_trivial`: `Quot.sound`
- `normalized_nontrivial`: `Quot.sound`
- `int_no_zero_divisors`: `propext`
- `sign_character_sum_zero`: `Quot.sound`, `propext`
- `gaussian_z4_sums`: no axioms
- `group_ring_cancellation_fails`: `Quot.sound`, `propext`

### 2.3 Axiom Audit & Proof Tactics
The receipt `dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_character_orthogonality_verification.json` records the axiom dependencies of each theorem under Lean core 4.33.0, no Mathlib. Tally over the 17 theorems: Quot.sound: 5; Quot.sound, propext: 2; none: 9; propext: 1. Allowed set in the receipt: `Quot.sound`, `propext`. No theorem depends on `sorryAx` or `Classical.choice`. `nontrivial_sum_zero` is the step that uses `NoZeroDivisors` (Lean header).

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Rust Oracle / Check Program**: `code/rust/checks/checks_g02/bin/check_primitive_difference.rs` (builds the scoped Lean module and takes the census of each theorem's axiom dependencies; it is the first entry of this node's `python_checks`)
- **Second registered check**: `code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs` (statement mutations of the Lean source that must fail to compile; gated by `OMEGA_TEST_LEAN_MUTATIONS=1`)
- **Rust Kernel Workspace**: none bound to this node in the DAG record.
- **Separate model of the mathematics**: the Rust kernels listed in the node's `artifacts.rust_modules` (finite checks only); the two checks above act on the Lean source.

### 3.2 Algorithmic Complexity
No complexity statement is made. `sumTo f N` is a recursion of length `N`; the theorems are identities about it for every `N`.

### 3.3 Exact Arithmetic & Refusal Semantics
All scalar arithmetic is through the `Scalars` fields or exact `Int` arithmetic. No floating point enters. There is no refusal path.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
The node would be falsified by a Lean core derivation of `False` from the stated hypotheses, by a receipt whose `source_sha256` no longer matches `../../../fm/lean/Math/FiniteToContinuum/CharacterOrthogonality.lean`, by an axiom outside `propext` and `Quot.sound` appearing in the census, or by one of the mutations of §4.2 compiling.

### 4.2 Concrete Negative Controls & Countermodels
- `group_ring_cancellation_fails`: in `groupRing` the character `regularChar` has `χ 1 ≠ 1`, its sum is not zero, `(1, -1) * (1, 1) = 0`, and `NoZeroDivisors groupRing` fails.
- `sign_character_sum_zero` and `gaussian_z4_sums` are positive fixtures: the sign character of Z/2 over `Int` sums to zero, and the four characters `x ↦ i^(k x)` of Z/4 on Gaussian-integer pairs sum to `(4, 0)`, `(0, 0)`, `(0, 0)`, `(0, 0)`.
- Statement mutations in `code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs` for this module, each of which must fail to compile: `O1_cancellation_without_domain`, `O2_character_without_period`, `O3_gaussian_trivial_sum`, `O4_group_ring_is_domain`, `O5_sign_sum_two`, `O6_translate_changes_sum`.

### 4.3 Test Suite Integration
- **Unit Tier**: none bound to this node.
- **Integration Tier**: `code/rust/checks/checks_g02/tests/test_lean_receipts.rs` (every registered receipt matches its Lean source hash and schema; this module is registered in `code/rust/checks/checks_g02/bin/check_primitive_difference.rs`).
- **End-to-End Tier**: none bound to this node.
- **Mutation Tier**: `code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`
- **Downstream Children**: `DER-176`, `IMG-03`, `OWE-48`

Edges as recorded in `dag/derivation_dag.json`:

- from `OWE-01` (requires_admission; OWED; Constructive Type-Theoretic Host Substrate (S0)): Lean 4.33 core is the host logic (S0_lean_core_host).
- to `DER-176` (derives; DERIVED; Normalized Character Sums Equal [k = 0] at Every Level Above the Frequency, Given Primitive Roots of Unity): imports CharacterOrthogonality and uses Scalars, NoZeroDivisors, sumTo and nontrivial_sum_zero
- to `IMG-03` (extends_to; IMAGINED; L1-to-L2 Parseval Phase Bridge and Complex Hilbert Amplitude Emergence): exact orthogonality of finite characters is the finite side of the Parseval phase bridge
- to `OWE-48` (motivates_bridge; OWED; Circle Dual U(1) and the Haar Integral of Characters, Integral of e_k Equal to [k = 0]): the normalized finite sums are the finite side of the Haar integral of characters
