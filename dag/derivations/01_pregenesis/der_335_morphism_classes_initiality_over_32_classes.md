---
id: "DER-335"
code: "L57-MORPHISM-CLASSES-INITIALITY-OVER-32-CLASSES"
title: "Morphism Classes and Initiality: Which of 32 Classes of Maps Leave a Two-Element Pointed Candidate with Exactly One Map into Every Object"
stage: "01_pregenesis"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
uuid: "d4b85afa-054a-581b-8467-ea2ebed1d5b5"
spine_rung: "1"
dag_layer: "1_PRE_SEAL_MARK_AND_TORSOR"
parents:
  - "OWE-01"
  - "DER-102"
children: []
ledger_rows:
  - "N03"
  - "N05"
lean_module: "WitnessedDifference.MorphismClasses"
lean_file: "fm/lean/Math/WitnessedDifference/MorphismClasses.lean"
receipt: "dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_morphism_classes_verification.json"
lean_theorems:
  - "not_both"
  - "injective_of_ne"
  - "D2_witness"
  - "D2_irrefl"
  - "S2_irrefl"
  - "irrefl_witness_ne"
  - "two_element_pointed_map_unique"
  - "D2_initial_P_E"
  - "FULL2_initial_P_NE"
  - "no_injection_into_point"
  - "no_surjection_onto_three"
  - "two_copies_not_unique"
  - "diagonal_candidate_not_pointed_into_D2"
  - "extra_edge_not_into_D2"
  - "non_edge_not_into_point"
  - "pointed_map_injective_of_irrefl"
  - "two_element_initial_P_I_irrefl"
  - "D2_initial_P_E_I_irrefl"
  - "S2_initial_P_NE_irrefl"
  - "S2_initial_P_NE_I_irrefl"
  - "S2_not_P_E_into_D2"
  - "D2_not_P_NE_into_S2"
  - "no_surjection_onto_three_irrefl"
  - "two_irrefl_copies_not_unique"
  - "initial_P_iff"
  - "initial_P_E_iff"
  - "initial_P_NE_iff"
  - "not_initial_P_E_NE"
  - "admits_primary_iff"
  - "admits_primary_exactly"
  - "admits_secondary_iff"
  - "admits_secondary_exactly"
  - "d2_initial_iff_P_E_cell"
  - "s2_no_hom_iff_P_E_cell"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g08/bin/check_morphism_classes.rs"
  - "code/rust/checks/checks_g08/tests/test_check_morphism_classes.rs"
  - "code/rust/checks/checks_g08/tests/test_morphism_classes_mutations.rs"
  - "code/rust/tests/spine/floor.rs"
rust_oracle: "code/rust/math/information_theory/floor.rs"
test_tiers:
  unit: "code/rust/tests/spine/floor.rs"
  integration: "code/rust/tests/spine/floor.rs"
  e2e: "code/rust/tests/spine/floor.rs"
  mutation: "code/rust/checks/checks_g08/tests/test_morphism_classes_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-335: Morphism Classes and Initiality: Which of 32 Classes of Maps Leave a Two-Element Pointed Candidate with Exactly One Map into Every Object

- **Statement** Across all 32 morphism/object classes (`P`, `E`, `NE`, `I`, `S` combinations), exact initiality of a two-element pointed candidate occurs precisely in the characterizing cells (`d2_initial_iff_P_E_cell` for edge-preserving maps `(P, E)` with `D2`, and `(P, NE)` for non-edge-preserving maps with `FULL2` / irreflexive `S2`: `FULL2_initial_P_NE`, `S2_initial_P_NE_irrefl`). Combining both `E` and `NE` excludes any initial object (`not_initial_P_E_NE`), while dropping edge preservation or point preservation breaks either existence or uniqueness (`no_surjection_onto_three`, `two_copies_not_unique`, `diagonal_candidate_not_pointed_into_D2`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` (`OWE-01`), extending `DER-102`. Task: exhibit a two-element candidate with a unique morphism into every target object; comparison class: the 32 combinations of structural constraints (`P`, `E`, `NE`, `I`, `S`) over finite/general carriers; no numerical cost measure beyond the 2-element cardinality (`two_element_pointed_map_unique`).

- **Discharges / Extends** Completes `DER-102` by exhausting the 32 morphism classes, establishing both positive cell theorems (`D2_initial_P_E`, `S2_initial_P_NE_irrefl`) and explicit non-initiality obstructions (`s2_no_hom_iff_P_E_cell`, `not_initial_P_E_NE`).

- **Counterexamples / Excluded Scope** Under combined `(P, E, NE)`, targets like `D2` vs `S2` exclude mutual maps (`S2_not_P_E_into_D2`, `D2_not_P_NE_into_S2`, `not_initial_P_E_NE`), while `two_copies_not_unique` and `no_surjection_onto_three` refute alternative candidates across the remaining classes.

- **Lean / Rust / Receipt Pointers** [MorphismClasses Lean](../../../fm/lean/Math/WitnessedDifference/MorphismClasses.lean) · [Lean receipt](evidence_lean_receipts_wdp_morphism_classes_verification.json) · [Rust primitive check](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs) · [Rust mutation tests](../../../code/rust/checks/checks_g08/tests/test_morphism_classes_mutations.rs) · [Rust spine floor tests](../../../code/rust/tests/spine/floor.rs)

countermodel: Requiring simultaneous edge and non-edge preservation `(P, E, NE)` renders `D2` and `S2` incompatible (`not_initial_P_E_NE`); similarly, `diagonal_candidate_not_pointed_into_D2` and `two_irrefl_copies_not_unique` fail point-preservation or uniqueness.

obstructs: Two-element initiality cannot survive arbitrary weakening or simultaneous tightening of `(P, E)`/`(P, NE)` map constraints across the 32 classes.

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-335` (`L57-MORPHISM-CLASSES-INITIALITY-OVER-32-CLASSES`), bucket `DERIVED`, status `LEAN4_AND_PYTHON_VERIFIED`, DAG layer `1_PRE_SEAL_MARK_AND_TORSOR`. In `../08_spine/codex_spine.md` it is a derived node of rung 1 (Floor).

- **Layer of the claim**: formal distinctions only; none is an operational specification or a performed witnessing.
- **Source**: Core-only reconstruction of 19L57G1 at revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, file `research/s9_obligations/lean/S9Obligations/MorphismClasses.lean`, claim registry unit L57-research-18. The module imports `WitnessedDifference.PointedInitiality` (DER-102).

### 1.2 Statement as registered in the DAG

The statement field of the node in `dag/derivation_dag.json`, verbatim:

> In fm/lean/Math/WitnessedDifference/MorphismClasses.lean (a core-only reconstruction of 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, file research/s9_obligations/lean/S9Obligations/MorphismClasses.lean, claim registry unit L57-research-18; formal distinctions only, none an operational specification or a performed witnessing). Declared setting, supplied and not derived: candidates are pointed relations on Bool with an asserted pair; objects of the primary class are carriers with a relation, two points and the pair asserted, with no irreflexivity and equal points allowed, and objects of the secondary class are those with an irreflexive relation; a class of maps is a subset of the menu P (points preserved), E (edges preserved), NE (non-edges preserved, in the not-to-not form), I (injective), S (surjective); a candidate is initial for a class when every object, on every carrier, has exactly one map of the class from it. Result over the 32 classes: over the primary object class a class leaves some candidate initial exactly when it contains P, contains neither I nor S, and does not contain both E and NE, that is, exactly for {P}, {P,E} and {P,NE} (admits_primary_iff, admits_primary_exactly); over the secondary object class exactly when it contains P, does not contain S and does not contain both E and NE, that is, for those three and the same with I added (admits_secondary_iff, admits_secondary_exactly). Per class over the primary object class: for {P} a candidate is initial exactly when its two points differ (initial_P_iff); for {P,E} exactly when they differ and it asserts only its designated pair (initial_P_E_iff); for {P,NE} with a decidable candidate exactly when they differ and it asserts every pair (initial_P_NE_iff); for {P,E,NE} never (not_initial_P_E_NE). Countermodel objects: the one-point object with a loop against I and against NE with a non-edge (no_injection_into_point, non_edge_not_into_point), three points against S (no_surjection_onto_three, no_surjection_onto_three_irrefl), two disjoint copies of the candidate against classes without P (two_copies_not_unique, two_irrefl_copies_not_unique), and D2 and S2 against each other (S2_not_P_E_into_D2, D2_not_P_NE_into_S2, extra_edge_not_into_D2). Over irreflexive objects a point-preserving map out of a candidate pointed at two distinct points is injective (pointed_map_injective_of_irrefl). Overlap with DER-102, stated: D2_initial_P_E is d2_initial and S2_not_P_E_into_D2 is s2_no_hom_to_d2 of PointedInitiality, restated in the unbundled form the classification needs. Bridge to DER-102, as equivalences of statements: Initial d2 of PointedInitiality holds exactly when the unbundled {P,E} cell of D2 holds (d2_initial_iff_P_E_cell), and its s2_no_hom_to_d2 holds exactly when the unbundled negative cell of S2 against D2 holds (s2_no_hom_iff_P_E_cell); the cells keep their own proofs. Scope: the declared menu, the two declared object classes and candidates on Bool; nothing is said about other conditions, other object classes or other candidate carriers; for {P} the initial candidate is not unique; no cost measure occurs. Admissions: S0_lean_core_host; the candidates, the menu and the object classes are declared parameters of the statements. Not carried: the bounded table of the source over objects of carrier at most 4; a derivation of the pointing, of the pair or of the two-element carrier.

### 1.3 What is supplied

Admissions named on the node and the owed node that provides each (admissions catalog of the DAG):

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).

Supplied in the statements themselves, without a catalog key:

- The declared setting, supplied and not derived: candidates are pointed relations on `Bool` with an asserted pair.
- Two declared object classes. Primary: carriers with a relation, two points and the pair asserted, with no irreflexivity and equal points allowed. Secondary: those with an irreflexive relation.
- The menu of five conditions on a map: P (points preserved), E (edges preserved), NE (non-edges preserved, in the not-to-not form), I (injective), S (surjective). A class of maps is a subset of the menu, so there are 32 classes.
- Decidability of the candidate relation, as an instance argument of `initial_P_NE_iff` only.

### 1.4 Definitions

- `PreservesPoints f a0 b0 a b := f a0 = a ∧ f b0 = b`; `PreservesEdges r0 r f := ∀ x y, r0 x y → r (f x) (f y)`; `PreservesNonEdges r0 r f := ∀ x y, ¬ r0 x y → ¬ r (f x) (f y)`; `Injective f`; `Surjective f`. All are stated for maps `f : Bool → α`.
- `MClass` is a record of five Booleans `P E NE I S`; `C.Cond r0 a0 b0 r a b f` is the conjunction of the conditions switched on in `C`.
- `C.InitialPrimary r0 a0 b0`: for every type `α`, relation `r` and points `a b` with `r a b`, there is a map satisfying `C.Cond` and every map satisfying `C.Cond` agrees with it pointwise. `C.InitialSecondary` is the same over irreflexive `r`.
- `C.AdmitsPrimary := ∃ r0 a0 b0, r0 a0 b0 ∧ C.InitialPrimary r0 a0 b0`; `C.AdmitsSecondary` also asks `Irrefl r0` and uses `InitialSecondary`.
- Named classes: `classP`, `classPE`, `classPNE`, `classPENE`, `classPI`, `classPEI`, `classPNEI`.
- Countermodel objects: `Full Unit` (one point with a loop), `Full (Fin 3)` and `ThreeChain` (three points), `Doubled r0` (two disjoint copies of the candidate), and `D2`, `S2`, `FULL2` on `Bool`.

### 1.5 Results

1. **Classification over the primary object class.** A class leaves some candidate initial exactly when it contains P, contains neither I nor S, and does not contain both E and NE: `C.AdmitsPrimary ↔ (C.P = true ∧ C.I = false ∧ C.S = false ∧ ¬ (C.E = true ∧ C.NE = true))` (`admits_primary_iff`), that is, exactly for {P}, {P,E} and {P,NE} (`admits_primary_exactly`).
2. **Classification over the secondary object class.** Exactly when the class contains P, does not contain S and does not contain both E and NE (`admits_secondary_iff`), that is, for the three classes above and the same with I added (`admits_secondary_exactly`).
3. **Per class, over the primary object class.** For {P} a candidate is initial exactly when its two points differ (`initial_P_iff`). For {P,E} exactly when they differ and it asserts only its designated pair (`initial_P_E_iff`). For {P,NE}, with a decidable candidate, exactly when they differ and it asserts every pair (`initial_P_NE_iff`). For {P,E,NE} never (`not_initial_P_E_NE`).
4. **Positive cells.** `two_element_pointed_map_unique`, `D2_initial_P_E`, `FULL2_initial_P_NE`; over irreflexive objects `two_element_initial_P_I_irrefl`, `D2_initial_P_E_I_irrefl`, `S2_initial_P_NE_irrefl`, `S2_initial_P_NE_I_irrefl`.
5. **Countermodel objects.** The one-point object with a loop against I, and against NE when the candidate has a non-edge (`no_injection_into_point`, `non_edge_not_into_point`); three points against S (`no_surjection_onto_three`, `no_surjection_onto_three_irrefl`); two disjoint copies of the candidate against classes without P (`two_copies_not_unique`, `two_irrefl_copies_not_unique`); `D2` and `S2` against each other (`S2_not_P_E_into_D2`, `D2_not_P_NE_into_S2`, `extra_edge_not_into_D2`, `diagonal_candidate_not_pointed_into_D2`).
6. **Irreflexive objects.** A point-preserving map out of a candidate pointed at two distinct points is injective (`pointed_map_injective_of_irrefl`, with `irrefl_witness_ne`, `injective_of_ne`, `D2_irrefl`, `S2_irrefl`, `D2_witness`, `not_both`).
7. **Bridge to DER-102, as equivalences of statements.** `Initial d2` of PointedInitiality holds exactly when the unbundled {P,E} cell of `D2` holds (`d2_initial_iff_P_E_cell`), and its `s2_no_hom_to_d2` holds exactly when the unbundled negative cell of `S2` against `D2` holds (`s2_no_hom_iff_P_E_cell`). The cells keep their own proofs. The overlap is stated: `D2_initial_P_E` is `d2_initial` and `S2_not_P_E_into_D2` is `s2_no_hom_to_d2`, restated in the unbundled form the classification needs.

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** Given the declared menu, the two declared object classes and candidates on `Bool`, the two classifications and the per-class criteria hold with no further hypothesis (decidability of the candidate for `initial_P_NE_iff`). Which of the three admitting classes is used is not forced by this node; for {P} the initial candidate is not unique (every candidate with two distinct points is initial).

**Admitted.** The candidates, the menu and the object classes are declared parameters of the statements. The choice of {P,E}, which is the class of DER-102, is a choice among three admitting classes over the primary object class and six over the secondary one.

### 1.7 What this node does not show

- Scope is the declared menu, the two declared object classes and candidates on `Bool`. Nothing is said about other conditions, other object classes or other candidate carriers.
- No cost measure occurs and no minimum is claimed. "Exactly one map into every object" is a uniqueness statement in a declared class, not a least-cost statement.
- Not carried, as the DAG statement lists: the bounded table of the source over objects of carrier at most 4; a derivation of the pointing, of the pair or of the two-element carrier.
- The node does not rank {P}, {P,E} and {P,NE} against each other.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.MorphismClasses`, file `fm/lean/Math/WitnessedDifference/MorphismClasses.lean`.
- **Imports**: `WitnessedDifference.PointedInitiality`. No Mathlib.
- **Receipt**: `dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_morphism_classes_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`.
- **Source hash in the receipt**: `5d3f6b92065efb8885b492b1577dced8fb21f9b1a31201e39877510fba4e41fa` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 34 theorems of the module; 34 are bound to this node in the DAG.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module, up to the `:=` that begins each proof.

```lean
theorem admits_primary_iff (C : MClass) :
    C.AdmitsPrimary ↔ (C.P = true ∧ C.I = false ∧ C.S = false ∧ ¬ (C.E = true ∧ C.NE = true))

theorem admits_primary_exactly (C : MClass) :
    C.AdmitsPrimary ↔ (C = classP ∨ C = classPE ∨ C = classPNE)

theorem admits_secondary_iff (C : MClass) :
    C.AdmitsSecondary ↔ (C.P = true ∧ C.S = false ∧ ¬ (C.E = true ∧ C.NE = true))

theorem admits_secondary_exactly (C : MClass) :
    C.AdmitsSecondary ↔
      (C = classP ∨ C = classPE ∨ C = classPNE ∨ C = classPI ∨ C = classPEI ∨ C = classPNEI)

theorem initial_P_iff (r0 : Bool → Bool → Prop) (a0 b0 : Bool) :
    classP.InitialPrimary r0 a0 b0 ↔ a0 ≠ b0

theorem initial_P_E_iff (r0 : Bool → Bool → Prop) (a0 b0 : Bool) :
    classPE.InitialPrimary r0 a0 b0 ↔ (a0 ≠ b0 ∧ ∀ x y, r0 x y → x = a0 ∧ y = b0)

theorem initial_P_NE_iff (r0 : Bool → Bool → Prop) [∀ x y, Decidable (r0 x y)]
    (a0 b0 : Bool) :
    classPNE.InitialPrimary r0 a0 b0 ↔ (a0 ≠ b0 ∧ ∀ x y, r0 x y)

theorem not_initial_P_E_NE (r0 : Bool → Bool → Prop) (a0 b0 : Bool) :
    ¬ classPENE.InitialPrimary r0 a0 b0

theorem pointed_map_injective_of_irrefl {α : Type} {r : α → α → Prop} (hi : Irrefl r)
    {a b : α} (h : r a b) (a0 b0 : Bool) (hne : a0 ≠ b0) (f : Bool → α)
    (hp : PreservesPoints f a0 b0 a b) : Injective f

theorem d2_initial_iff_P_E_cell :
    PointedInitiality.Initial PointedInitiality.d2 ↔
      ∀ (α : Type) (r : α → α → Prop) (a b : α), r a b →
        ∃ f : Bool → α, (PreservesPoints f false true a b ∧ PreservesEdges D2 r f) ∧
          ∀ g : Bool → α, (PreservesPoints g false true a b ∧ PreservesEdges D2 r g) →
            ∀ t, g t = f t
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `Quot.sound`, `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem bound to this node depends on `Classical.choice` or `sorryAx`.

- **No axioms** (25): `not_both`, `injective_of_ne`, `D2_witness`, `D2_irrefl`, `S2_irrefl`, `irrefl_witness_ne`, `two_element_pointed_map_unique`, `D2_initial_P_E`, `FULL2_initial_P_NE`, `no_injection_into_point`, `two_copies_not_unique`, `diagonal_candidate_not_pointed_into_D2`, `non_edge_not_into_point`, `pointed_map_injective_of_irrefl`, `two_element_initial_P_I_irrefl`, `D2_initial_P_E_I_irrefl`, `S2_initial_P_NE_irrefl`, `S2_initial_P_NE_I_irrefl`, `S2_not_P_E_into_D2`, `D2_not_P_NE_into_S2`, `two_irrefl_copies_not_unique`, `initial_P_iff`, `initial_P_NE_iff`, `not_initial_P_E_NE`, `s2_no_hom_iff_P_E_cell`
- **`Quot.sound`** (1): `d2_initial_iff_P_E_cell`
- **`Quot.sound`, `propext`** (8): `no_surjection_onto_three`, `extra_edge_not_into_D2`, `no_surjection_onto_three_irrefl`, `initial_P_E_iff`, `admits_primary_iff`, `admits_primary_exactly`, `admits_secondary_iff`, `admits_secondary_exactly`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node in the DAG

- `scripts/check_primitive_difference.py`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `scripts/check_morphism_classes.py`: finite computation, standard library only, independent of the Lean module (see §4.2).
- `tests/test_check_morphism_classes.py`: unit tests of the finite-computation script of the same name.
- `tests/test_morphism_classes_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the finite computations, where present, are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node: a search of `code/` for the module name `MorphismClasses` finds nothing. The checks that bear on this node are those of 3.1 and the receipt of §2.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a bound theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `Quot.sound`, `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- Each excluded condition has its countermodel object (item 5); each is a negative fixture for one clause of the classification.
- `not_initial_P_E_NE` is the control on combining E and NE.
- Finite computation independent of Lean: `scripts/check_morphism_classes.py` enumerates the 32 candidates and 32 classes against objects on carriers of size 1 to 3 (tested by `tests/test_check_morphism_classes.py`). The computation is bounded; the Lean statements quantify over every carrier.
- Statement mutations: `tests/test_morphism_classes_mutations.py`; each mutant must fail to compile.

### 4.3 DAG edges

Parents (edges into this node):

- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). Lean 4.33 core is the host logic (S0_lean_core_host).
- `DER-102` (derives; DERIVED): Pointed Initiality: Unique Maps from the Oriented Two-Point Witness. imports PointedInitiality and uses its candidates D2 and S2 and its predicate Irrefl; two cells restate d2_initial and s2_no_hom_to_d2 in the unbundled form of the menu, and the conditions NE, I, S, the irreflexive object class and the classification over 32 classes are added; two equivalences tie those cells to the bundled statements of PointedInitiality

Children (edges out of this node):

- None. The node is a leaf of the DAG at the time of writing.
