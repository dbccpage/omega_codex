---
id: "DER-174"
code: "FTC-FINITE-CYCLIC-PONTRYAGIN-DUALITY"
title: "ftc_finite_cyclic_pontryagin_duality"
stage: "08_finite_to_continuum"
status: "DERIVED"
uuid: "227bb938-94cf-583f-840b-574a32c9ab83"
parents:
  - "OWE-01"
children:
  - "IMG-03"
  - "DER-330"
ledger_rows:
  - "N23"
  - "N30"
lean_module: "FiniteToContinuum.FiniteCyclicDuality"
lean_theorems:
  - "pair_lt"
  - "pair_symm"
  - "pair_add_left"
  - "pair_add_right"
  - "pair_mod_left"
  - "pair_mod_right"
  - "pair_one"
  - "pair_period"
  - "nondegenerate"
  - "Character.map_zero"
  - "Character.eq_pair"
  - "character_is_index"
  - "index_injective"
  - "index_additive"
  - "points_separated"
  - "pair2_axis1"
  - "pair2_axis2"
  - "nondegenerate2"
  - "points_separated2"
  - "split_axes"
  - "period_forces_multiple"
  - "character2_is_pairing"
  - "Character.period"
  - "pair2_symm"
  - "pair2_mod"
  - "character2_is_bounded_pairing"
  - "index2_injective"
rust_oracle: "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
test_tiers:
  unit: null
  integration: "code/rust/checks/checks_g02/tests/test_lean_receipts.rs"
  e2e: null
  mutation: "code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-174: Finite Cyclic Duality: Additive Characters of Z/N and of Z/N1 x Z/N2 Correspond to Index Pairings, and Characters Separate Points

## §1. Mathematical Statement

**Reading for presentations.** The finite group Z/N can be presented by its points or by its characters. This node states that the two presentations match exactly at the finite stage. Every additive map from the naturals into residues mod `N` is the pairing with one index, `x ↦ k x mod N` with `k` the value at 1, so characters are presented by indices below `N`, and distinct indices below `N` give distinct characters. In the other direction characters separate points: two residues below `N` on which every character agrees are equal. Sameness of two points is therefore decided by their character values, and sameness of two characters by their index. The same is stated for Z/N1 × Z/N2 with index pairs. What is not paid for is the target of a character: values are residues `j < N` standing for the turns `j/N`, and the circle itself is not constructed (owed in OWE-48). Surjectivity of the evaluation into the double dual is not stated.

### 1.1 Context & Scope
This derivation manuscript records the formal statement, the Lean 4.33.0 correspondence, the executable checks and the falsification boundary for node `DER-174` (`FTC-FINITE-CYCLIC-PONTRYAGIN-DUALITY`), stage `08_finite_to_continuum`, DAG layer `3_FINITE_OBSTRUCTION_AND_GAUGE`, bucket `DERIVED`, status detail `LEAN4_AND_PYTHON_VERIFIED`. It belongs to rung 5 (Presentation) of `../08_spine/codex_spine.md`. The module has no imports. It gives new statements for the finite stages 0 and 1 named in the node statement; residues are natural numbers with explicit bounds.

### 1.2 Formal Mathematical Statement
The node statement, as recorded in `dag/derivation_dag.json`:

> In ../../../fm/lean/Math/FiniteToContinuum/FiniteCyclicDuality.lean (new statements for the finite stages 0 and 1 of atlas/finite_to_continuum/code/pontryagin_duality.py and of atlas/finite_to_continuum/code/coda_2d_pontryagin.py, whose classes DiscreteLatticeFourier and Discrete2DTorusFourier loop without evaluating a character). A character of Z/N takes values in the turns j/N of the circle, written as the residue j < N; the circle is not constructed. The pairing pair N k x = k x mod N is bounded, symmetric, additive in each argument, invariant under reducing either argument mod N, and nondegenerate (pair_lt, pair_symm, pair_add_left, pair_add_right, pair_mod_left, pair_mod_right, pair_one, pair_period, nondegenerate). A character is an additive map Nat -> Z/N (structure Character); it kills the period, so it factors through Z/N (Character.period), and it equals pair N (chi 1), so the index map Z/N -> Hom(Z/N, Z/N) is an additive bijection (Character.map_zero, Character.eq_pair, character_is_index, index_injective, index_additive); characters separate points, i.e. the bidual evaluation is injective, its surjectivity is not stated (points_separated). For Z/N1 x Z/N2 the circle-valued pairing k1 x1/N1 + k2 x2/N2 mod 1, written as a residue mod N1 N2, restricts to each axis, is symmetric in index and point, nondegenerate and separates points (pair2_axis1, pair2_axis2, pair2_symm, nondegenerate2, points_separated2); every additive map on Nat x Nat that kills both periods is the pairing with an index pair, which may be reduced below the periods, every index pair gives such a character, and index pairs below the periods give distinct characters, so these characters correspond one to one to index pairs below the periods (split_axes, period_forces_multiple, character2_is_pairing, pair2_mod, character2_is_bounded_pairing, ofIndex2, index2_injective). Admissions: S0_lean_core_host; chosen carrier: residues as Nat with explicit bounds. OPEN/OWED, not carried: the circle group itself and characters valued in it (OWED OWE-48); finite abelian groups other than one or two cyclic factors.

### 1.3 Admitted Structural Imports
- **Declared Host & Regime Admissions**: `S0_lean_core_host`
- **Named hypotheses and free inputs**: Positivity of the moduli (`0 < N`, `0 < N1`, `0 < N2`) where stated; bounds `x < N`, `k < N` in the injectivity and separation statements. A `Character N` is a structure with fields `toFun`, `lt` and `add`; a `Character2 N1 N2` also carries `kill1` and `kill2`.
- **Carrier Domain**: Residues as `Nat` with explicit bounds; characters as maps on `Nat` (and `Nat × Nat`) that vanish on the periods, so that they factor through the finite groups (`Character.period`).

### 1.4 Governing Obligation
Keep the 27 theorems of `FiniteToContinuum.FiniteCyclicDuality` (`../../../fm/lean/Math/FiniteToContinuum/FiniteCyclicDuality.lean`) checked by `code/rust/checks/checks_g02/bin/check_primitive_difference.rs` against the receipt `dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_finite_cyclic_duality_verification.json`, with every axiom dependency inside the receipt's allowed set (`Quot.sound`, `propext`), no `sorry` and no `Classical.choice`.

### 1.5 Claim Hygiene Scope
- **Kind of claim**: The node record and the Lean header do not name one of the four kinds (formal distinction, structural obstruction, operational specification, performed witnessing). Read by content, and this is a reading of this manuscript and not a recorded label: formal distinction on declared finite carriers, namely an exact correspondence between indices and additive maps and a separation statement. It is not an operational specification and not a performed witnessing. The DAG gives it `evidence_class` `FORMALLY_CORRESPONDENT`.
- **What it supports**: Bi-additivity, symmetry and nondegeneracy of `pair N`; every `Character N` equals `pair N (φ 1)`, with `φ 1 < N`; injectivity and additivity of the index map on indices below `N`; separation of points below `N`; the corresponding statements for the two-factor pairing `pair2`, with every `Character2` a pairing with an index pair below the periods and distinct such pairs giving distinct characters.
- **What it does not support**: The circle group and characters valued in it (owed, OWE-48); finite abelian groups other than one or two cyclic factors; surjectivity of the evaluation map into the double dual; any continuum statement.
- **Minimum or bound**: None is claimed.
- **Narrowest defensible claim**: For all natural numbers satisfying the stated bounds, the quoted equalities and implications about `pair`, `Character`, `pair2` and `Character2` hold in Lean core 4.33.0 with axioms inside `propext` and `Quot.sound`.
- **Next test needed**: The items the node statement lists as not carried: the circle as the value group (OWE-48) and finite abelian groups with more than two cyclic factors.

---

## §2. Formal Proof Correspondence

### 2.1 Lean 4 Module
- **Module**: `FiniteToContinuum.FiniteCyclicDuality`
- **Source File**: `../../../fm/lean/Math/FiniteToContinuum/FiniteCyclicDuality.lean`
- **Verification Receipt**: `dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_finite_cyclic_duality_verification.json` (`verified`: true; `theorems_checked`: 27; toolchain `leanprover/lean4:v4.33.0`; `source_sha256`: `afd55be5b7fa846cd15327326f8c985352fb953b5de922ed4b6132ee400bca5f`)
- **Direct imports recorded in the receipt**: none
- **Legacy source and differences**: New statements for stages 0 and 1 of `atlas/finite_to_continuum/code/pontryagin_duality.py` and of `atlas/finite_to_continuum/code/coda_2d_pontryagin.py`; the node statement says the classes `DiscreteLatticeFourier` and `Discrete2DTorusFourier` there loop without evaluating a character. Those two Python files are not present at these paths in this checkout, so the comparison is taken from the node statement and the Lean header.

### 2.2 Primary Declarations & Theorems
Main statements, quoted from `../../../fm/lean/Math/FiniteToContinuum/FiniteCyclicDuality.lean`; theorem statements have their line breaks collapsed and stop before the proof, definitions and structures are as written:

```lean
def pair (N k x : Nat) : Nat := (k * x) % N
structure Character (N : Nat) where
  toFun : Nat → Nat
  lt : ∀ x, toFun x < N
  add : ∀ x y, toFun (x + y) = (toFun x + toFun y) % N
theorem nondegenerate (N k : Nat) (h : ∀ x, pair N k x = 0) : k % N = 0
theorem Character.eq_pair {N : Nat} (φ : Character N) (x : Nat) : φ.toFun x = pair N (φ.toFun 1) x
theorem character_is_index {N : Nat} (h : 0 < N) (φ : Character N) : φ.toFun 1 < N ∧ ∀ x, φ.toFun x = (ofIndex N (φ.toFun 1) h).toFun x
theorem index_injective (N k k' : Nat) (h : 0 < N) (hk : k < N) (hk' : k' < N) (he : ∀ x, (ofIndex N k h).toFun x = (ofIndex N k' h).toFun x) : k = k'
theorem index_additive (N k k' x : Nat) (h : 0 < N) : (ofIndex N (k + k') h).toFun x = ((ofIndex N k h).toFun x + (ofIndex N k' h).toFun x) % N
theorem points_separated (N x y : Nat) (hx : x < N) (hy : y < N) (he : ∀ k, pair N k x = pair N k y) : x = y
theorem Character.period {N : Nat} (φ : Character N) : φ.toFun N = 0
def pair2 (N1 N2 k1 k2 x1 x2 : Nat) : Nat :=
  (k1 * x1 * N2 + k2 * x2 * N1) % (N1 * N2)
structure Character2 (N1 N2 : Nat) where
  toFun : Nat → Nat → Nat
  lt : ∀ x1 x2, toFun x1 x2 < N1 * N2
  add : ∀ x1 x2 y1 y2, toFun (x1 + y1) (x2 + y2) = (toFun x1 x2 + toFun y1 y2) % (N1 * N2)
  kill1 : toFun N1 0 = 0
  kill2 : toFun 0 N2 = 0
theorem nondegenerate2 (N1 N2 k1 k2 : Nat) (h1 : 0 < N1) (h2 : 0 < N2) (h : ∀ x1 x2, pair2 N1 N2 k1 k2 x1 x2 = 0) : k1 % N1 = 0 ∧ k2 % N2 = 0
theorem points_separated2 (N1 N2 x1 x2 y1 y2 : Nat) (h1 : 0 < N1) (h2 : 0 < N2) (hx1 : x1 < N1) (hy1 : y1 < N1) (hx2 : x2 < N2) (hy2 : y2 < N2) (he : ∀ k1 k2, pair2 N1 N2 k1 k2 x1 x2 = pair2 N1 N2 k1 k2 y1 y2) : x1 = y1 ∧ x2 = y2
theorem character2_is_bounded_pairing (N1 N2 : Nat) (h1 : 0 < N1) (h2 : 0 < N2) (φ : Character2 N1 N2) : ∃ k1 k2, k1 < N1 ∧ k2 < N2 ∧ ∀ x1 x2, φ.toFun x1 x2 = pair2 N1 N2 k1 k2 x1 x2
theorem index2_injective (N1 N2 k1 k2 l1 l2 : Nat) (h1 : 0 < N1) (h2 : 0 < N2) (hk1 : k1 < N1) (hl1 : l1 < N1) (hk2 : k2 < N2) (hl2 : l2 < N2) (he : ∀ x1 x2, pair2 N1 N2 k1 k2 x1 x2 = pair2 N1 N2 l1 l2 x1 x2) : k1 = l1 ∧ k2 = l2
```

All 27 theorems bound to this node, with the axiom dependencies the receipt records for each:

- `pair_lt`: no axioms
- `pair_symm`: no axioms
- `pair_add_left`: `propext`
- `pair_add_right`: `propext`
- `pair_mod_left`: `propext`
- `pair_mod_right`: `propext`
- `pair_one`: no axioms
- `pair_period`: `propext`
- `nondegenerate`: no axioms
- `Character.map_zero`: `Quot.sound`, `propext`
- `Character.eq_pair`: `Quot.sound`, `propext`
- `character_is_index`: `Quot.sound`, `propext`
- `index_injective`: `propext`
- `index_additive`: `propext`
- `points_separated`: `propext`
- `pair2_axis1`: `propext`
- `pair2_axis2`: `propext`
- `nondegenerate2`: `Quot.sound`, `propext`
- `points_separated2`: `propext`
- `split_axes`: no axioms
- `period_forces_multiple`: `propext`
- `character2_is_pairing`: `Quot.sound`, `propext`
- `Character.period`: `Quot.sound`, `propext`
- `pair2_symm`: no axioms
- `pair2_mod`: `Quot.sound`, `propext`
- `character2_is_bounded_pairing`: `Quot.sound`, `propext`
- `index2_injective`: `propext`

### 2.3 Axiom Audit & Proof Tactics
The receipt `dag/derivations/08_finite_to_continuum/evidence/lean_receipts/ftc_finite_cyclic_duality_verification.json` records the axiom dependencies of each theorem under Lean core 4.33.0, no Mathlib. Tally over the 27 theorems: Quot.sound, propext: 8; none: 6; propext: 13. Allowed set in the receipt: `Quot.sound`, `propext`. No theorem depends on `sorryAx` or `Classical.choice`.

---

## §3. Computational Complexity / Mechanics

### 3.1 Implementation
- **Primary Rust Oracle / Check Program**: `code/rust/checks/checks_g02/bin/check_primitive_difference.rs` (builds the scoped Lean module and takes the census of each theorem's axiom dependencies; it is the first entry of this node's `python_checks`)
- **Second registered check**: `code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs` (statement mutations of the Lean source that must fail to compile; gated by `OMEGA_TEST_LEAN_MUTATIONS=1`)
- **Rust Kernel Workspace**: none bound to this node in the DAG record.
- **Separate model of the mathematics**: the Rust kernels listed in the node's `artifacts.rust_modules` (finite checks only); the two checks above act on the Lean source.

### 3.2 Algorithmic Complexity
No complexity statement is made. `pair` and `pair2` are closed arithmetic expressions in `Nat`; the theorems are quantified statements about them, not runs of a procedure.

### 3.3 Exact Arithmetic & Refusal Semantics
All arithmetic is exact natural-number arithmetic with `%`. No floating point enters. There is no refusal path; statements that need a positive modulus take it as a hypothesis.

---

## §4. Falsification Criteria / Negative Controls

### 4.1 Epistemic Falsification Boundary
The node would be falsified by a Lean core derivation of `False` from the stated hypotheses, by a receipt whose `source_sha256` no longer matches `../../../fm/lean/Math/FiniteToContinuum/FiniteCyclicDuality.lean`, by an axiom outside `propext` and `Quot.sound` appearing in the census, or by one of the mutations of §4.2 compiling. A pair of distinct residues below `N` with equal pairings against every index would contradict `points_separated`.

### 4.2 Concrete Negative Controls & Countermodels
- The module carries no negative fixture of its own; the bounds in `index_injective`, `points_separated`, `index2_injective` and `character2_is_bounded_pairing` are the hypotheses the mutations remove.
- Statement mutations in `code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs` for this module, each of which must fail to compile: `D1_nondegenerate_to_zero`, `D2_index_bound_too_small`, `D3_injective_without_bound`, `D4_pair2_wrong_weight`, `D5_separation_swapped`, `D6_character2_without_second_period`, `D7_index2_injective_without_bound`, `D8_character_kills_one`, `D9_bounded_pairing_too_small`.

### 4.3 Test Suite Integration
- **Unit Tier**: none bound to this node.
- **Integration Tier**: `code/rust/checks/checks_g02/tests/test_lean_receipts.rs` (every registered receipt matches its Lean source hash and schema; this module is registered in `code/rust/checks/checks_g02/bin/check_primitive_difference.rs`).
- **End-to-End Tier**: none bound to this node.
- **Mutation Tier**: `code/rust/checks/checks_g08/tests/test_ftc_lean_mutations.rs`

### 4.4 DAG Dependency Linkages
- **Upstream Parents**: `OWE-01`
- **Downstream Children**: `IMG-03`, `DER-330`

Edges as recorded in `dag/derivation_dag.json`:

- from `OWE-01` (requires_admission; OWED; Constructive Type-Theoretic Host Substrate (S0)): Lean 4.33 core is the host logic (S0_lean_core_host).
- to `IMG-03` (extends_to; IMAGINED; L1-to-L2 Parseval Phase Bridge and Complex Hilbert Amplitude Emergence): finite character duality is the finite side of the Parseval phase bridge
- to `DER-330` (derives; DERIVED; Characters of the Two-Point Exchange: Exactly Trivial and Sign; the Sign Follows Only from Supplied Nontriviality, and Relative Labels Need a Basepoint): imports FiniteToContinuum.FiniteCyclicDuality and uses Character, ofIndex and character_is_index at N = 2 (der174_character_has_exchange_character)
