---
id: "DER-87"
code: "H3V-IDENTIFICATION-OBSTRUCTION-CRITERION"
title: "Identification Obstruction: Merged Ends, Surviving Loops, and Removal-Only Repair"
stage: "01_pregenesis"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
uuid: "12d80c7c-a07e-50cf-afad-ea147caa7815"
spine_rung: "1"
dag_layer: "1_MINIMAL_CHAIN_CORE"
parents:
  - "OWE-01"
  - "DER-02"
  - "TFQ-0537"
children:
  - "DER-95"
  - "DER-147"
ledger_rows:
  - "N04"
  - "N08"
lean_module: "WitnessedDifference.IdentificationObstruction"
lean_file: "fm/lean/Math/WitnessedDifference/IdentificationObstruction.lean"
receipt: "dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_identification_obstruction_verification.json"
lean_theorems:
  - "image_loop_iff"
  - "legal_image_iff"
  - "merge_self_left"
  - "merge_self_right"
  - "merge_eq_merge"
  - "identification_obstructed_iff"
  - "identification_legal_iff"
  - "loop_survives_replacement"
  - "loop_survives_additions"
  - "only_removal_restores"
  - "only_removal_restores_not_not"
  - "fixtureA"
  - "fixtureB"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_identification_obstruction_mutations.rs"
  - "code/rust/tests/spine/floor.rs"
rust_oracle: "code/rust/math/information_theory/floor.rs"
test_tiers:
  unit: "code/rust/tests/spine/floor.rs"
  integration: "code/rust/tests/spine/floor.rs"
  e2e: "code/rust/tests/spine/floor.rs"
  mutation: "code/rust/checks/checks_g10/tests/test_identification_obstruction_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-87: Identification Obstruction: Merged Ends, Surviving Loops, and Removal-Only Repair

- **Statement** Merging two distinct endpoints of a witnessed edge creates a self-loop (`image_loop_iff`, `identification_obstructed_iff`), which survives any label replacement (`loop_survives_replacement`) or further additions (`loop_survives_additions`) and can only be eliminated by edge removal (`only_removal_restores`). Legal (loop-free) images coincide with non-identification of endpoints (`identification_legal_iff`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` (`OWE-01`), extending `DER-02` and `TFQ-0537`. Holds on finite relation-graph states with point-merge maps and replacement/addition/removal edits. This is a formal-distinction claim only.

- **Discharges / Extends** Isolates why endpoint identification irreversibly obstructs irreflexivity under additive or relabeling edits (`fixtureA`, `fixtureB`), feeding `DER-95` and `DER-147`.

- **Counterexamples / Excluded Scope** Whenever merged ends coincide on a vertex (`merge_self_left`), replacing labels or adding extra edges leaves the self-loop intact (`loop_survives_replacement`, `loop_survives_additions`). No operational repair schedule or performed witness is supplied here.

- **Lean / Rust / Receipt Pointers** [IdentificationObstruction Lean](../../../fm/lean/Math/WitnessedDifference/IdentificationObstruction.lean) · [Lean receipt](evidence_lean_receipts_wdp_identification_obstruction_verification.json) · [Rust primitive check](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs) · [Rust mutation tests](../../../code/rust/checks/checks_g10/tests/test_identification_obstruction_mutations.rs) · [Rust spine floor tests](../../../code/rust/tests/spine/floor.rs)

countermodel: Merging the source and target vertices of a live edge yields a reflexive loop `(v, v)` that persists across all vertex relabelings and edge additions (`loop_survives_replacement`, `loop_survives_additions`).

obstructs: Vertex-identification quotient maps cannot remain legal (irreflexive) unless every identified pair has no connecting edge or explicit edge removal deletes the created loop.

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-87` (`H3V-IDENTIFICATION-OBSTRUCTION-CRITERION`), bucket `DERIVED`, status `LEAN4_AND_PYTHON_VERIFIED`, DAG layer `1_MINIMAL_CHAIN_CORE`. In `../08_spine/codex_spine.md` it is a derived node of rung 1 (Floor).

- **Layer of the claim**: formal distinction only (the layer named in the DAG statement). No operational specification and no performed witnessing is stated.
- **Source**: Core-only reconstruction of `H3V7N5QF@e38945d:lean4/H3V7N5QF/Basic.lean`. The legacy repository is a read-only reference; nothing is imported from it.

### 1.2 Statement as registered in the DAG

The statement field of the node in `dag/derivation_dag.json`, verbatim:

> In fm/lean/Math/WitnessedDifference/IdentificationObstruction.lean (core-only reconstruction of H3V7N5QF@e38945d:lean4/H3V7N5QF/Basic.lean; formal distinction only): the image of a relation under a replacement q has a loop iff q merges the two ends of an asserted pair (image_loop_iff, legal_image_iff); for a legal (irreflexive) relation, merging v into u creates a loop iff R u v or R v u, and stays legal iff neither holds (identification_obstructed_iff, identification_legal_iff, with DecidableEq T admitted for merge); a loop survives every replacement and every addition (loop_survives_replacement, loop_survives_additions); from a loop witness a legal target misses an assertion of the source, while from not-Legal alone only the double negation of that is carried (only_removal_restores, only_removal_restores_not_not). Negative fixtures on Fin 3 Bool tables are decided (fixtureA, fixtureB).

### 1.3 What is supplied

Admissions named on the node and the owed node that provides each (admissions catalog of the DAG):

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).

Supplied in the statements themselves, without a catalog key:

- `DecidableEq T` on the carrier, as an instance argument of `merge` and of every statement that mentions `merge` (items 2 and the helpers). It is named in the module and has no catalog key.
- Irreflexivity of the starting relation (`Legal R`) as a hypothesis of `identification_obstructed_iff` and `identification_legal_iff`.
- A loop witness (`∃ x, R x x`) as a hypothesis of `only_removal_restores`.
- The two Bool tables `tableA` and `tableB` on `Fin 3`, chosen fixtures.

### 1.4 Definitions

For types `T`, `U` and a relation `R : T → T → Prop`:

- `Legal R` is `∀ x, ¬ R x x` (no loop).
- `Image q R`, for a replacement `q : T → U`, relates `x'` to `y'` when `∃ x y, q x = x' ∧ q y = y' ∧ R x y`.
- `merge u v` is the map `x ↦ if x = v then u else x`. It sends `v` to `u` and fixes every other element, and it needs `DecidableEq T`.

### 1.5 Results

1. **Loops of an image.** For every `q` and `R`: `(∃ w, Image q R w w) ↔ ∃ x y, R x y ∧ q x = q y` (`image_loop_iff`), and `Legal (Image q R) ↔ ∀ x y, R x y → q x ≠ q y` (`legal_image_iff`). A replacement makes a loop exactly when it sends the two ends of an asserted pair to one element.
2. **One identification.** For `Legal R` and elements `u`, `v`: `(∃ w, Image (merge u v) R w w) ↔ (R u v ∨ R v u)` (`identification_obstructed_iff`) and `Legal (Image (merge u v) R) ↔ (¬ R u v ∧ ¬ R v u)` (`identification_legal_iff`). The helpers are `merge_self_left`, `merge_self_right` and `merge_eq_merge` (two distinct elements with equal images under `merge u v` are `u` and `v` in some order).
3. **A loop persists.** `R x x → Image q R (q x) (q x)` for every `q` (`loop_survives_replacement`), and `R x x → R' x x` whenever `R` is contained in `R'` (`loop_survives_additions`).
4. **A legal target misses an assertion.** From `∃ x, R x x` and `Legal R'`: `∃ x y, R x y ∧ ¬ R' x y` (`only_removal_restores`). From `¬ Legal R` in place of the loop witness the module carries `¬ ¬ ∃ x y, R x y ∧ ¬ R' x y` and no more (`only_removal_restores_not_not`).
5. **Decided fixtures.** `fixtureA`: `tableA` (the single pair 0 to 1 on `Fin 3`) is legal and merging 1 into 0 gives a loop at 0. `fixtureB`: `tableB` (pairs 0 to 1 and 1 to 2) is legal, 0 and 2 are unrelated in both orders, and merging 2 into 0 stays legal.

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** Given the host (OWE-01) and nothing else, items 1, 3 and 4 hold for every pair of types, every relation and every replacement; they have no hypothesis beyond those written in the statements. Item 2 is forced once `DecidableEq T` and `Legal R` are supplied. The gap between `only_removal_restores` and `only_removal_restores_not_not` is part of the result: without a loop witness the existence of a missing assertion is carried only under double negation.

**Admitted.** `DecidableEq T` (for `merge`), `Legal R` (item 2), the loop witness (item 4) and the fixtures are supplied. That a relation is asserted at all, and which pairs it asserts, is a parameter of every statement.

### 1.7 What this node does not show

- No minimum and no cost measure occurs. "Removal-only repair" in the title abbreviates item 4: a legal relation reached from a relation with a loop is missing at least one assertion of the source. No comparison class of repair operations is fixed, and no count of removed assertions is bounded.
- Item 2 is about the identification of one pair by `merge`. Identification of several pairs at once, or along an equivalence relation, is not stated here.
- The module states what a replacement does to a relation. It does not specify how an identification is carried out, and it records no performed identification.
- From `¬ Legal R` alone, the positive existence of a missing assertion is not derived.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.IdentificationObstruction`, file `fm/lean/Math/WitnessedDifference/IdentificationObstruction.lean`.
- **Imports**: none (Lean core only). No Mathlib.
- **Receipt**: `dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_identification_obstruction_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`.
- **Source hash in the receipt**: `36b5ce3e579fbfee2c6b1975f53d085ca853de57278d70d7ff17dee9661e5a13` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 13 theorems of the module; 13 are bound to this node in the DAG.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module, up to the `:=` that begins each proof.

```lean
theorem image_loop_iff (q : T → U) (R : T → T → Prop) :
    (∃ w, Image q R w w) ↔ ∃ x y, R x y ∧ q x = q y

theorem legal_image_iff (q : T → U) (R : T → T → Prop) :
    Legal (Image q R) ↔ ∀ x y, R x y → q x ≠ q y

theorem identification_obstructed_iff [DecidableEq T] {R : T → T → Prop} (h : Legal R)
    (u v : T) : (∃ w, Image (merge u v) R w w) ↔ (R u v ∨ R v u)

theorem identification_legal_iff [DecidableEq T] {R : T → T → Prop} (h : Legal R)
    (u v : T) : Legal (Image (merge u v) R) ↔ (¬ R u v ∧ ¬ R v u)

theorem loop_survives_replacement (q : T → U) {R : T → T → Prop} {x : T} (hx : R x x) :
    Image q R (q x) (q x)

theorem loop_survives_additions {R R' : T → T → Prop} (hsub : ∀ x y, R x y → R' x y)
    {x : T} (hx : R x x) : R' x x

theorem only_removal_restores {R R' : T → T → Prop} (hR : ∃ x, R x x) (hR' : Legal R') :
    ∃ x y, R x y ∧ ¬ R' x y

theorem only_removal_restores_not_not {R R' : T → T → Prop} (hR : ¬ Legal R)
    (hR' : Legal R') : ¬ ¬ ∃ x y, R x y ∧ ¬ R' x y
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem bound to this node depends on `Classical.choice` or `sorryAx`.

- **No axioms** (9): `image_loop_iff`, `legal_image_iff`, `merge_self_left`, `merge_self_right`, `merge_eq_merge`, `loop_survives_replacement`, `loop_survives_additions`, `only_removal_restores`, `only_removal_restores_not_not`
- **`propext`** (4): `identification_obstructed_iff`, `identification_legal_iff`, `fixtureA`, `fixtureB`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node in the DAG

- `scripts/check_primitive_difference.py`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `tests/test_identification_obstruction_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the finite computations, where present, are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node: a search of `code/` for the module name `IdentificationObstruction` finds nothing. The checks that bear on this node are those of 3.1 and the receipt of §2.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a bound theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- `fixtureA` and `fixtureB` are decided on `Fin 3` Bool tables: one identification that makes a loop and one that stays legal. They show both sides of `identification_obstructed_iff` occur.
- `only_removal_restores_not_not` is the control on `only_removal_restores`: it records that the weaker hypothesis gives the weaker conclusion.
- Statement mutations: `tests/test_identification_obstruction_mutations.py` changes definitions and statements so that they become false; each mutant must fail to compile (the Lean mutation tests are gated by `OMEGA_TEST_LEAN_MUTATIONS=1`).

### 4.3 DAG edges

Parents (edges into this node):

- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). IdentificationObstruction requires the Lean core host S0_lean_core_host.
- `DER-02` (extends_to; DERIVED): Two-Position Relation Census, C2 Torsor Displacement, and Closure/Merger Algebra. IdentificationObstruction extends the diagonal-merger collapse of TorsorAndOperations (merger_erases) to a criterion for when an identification creates a loop; bra-independence stays in offdiag_nonempty_iff.
- `TFQ-0537` (extends_to; DERIVED): Pointed Relation Independence and Local Apartness. Irreflexive related terms are distinct (TFQ-0537); identifying the two ends of an asserted pair is exactly what breaks irreflexivity.

Children (edges out of this node):

- `DER-95` (derives; DERIVED): Obstruction Readings on a Named One-Relation Change System: Local Cause vs Outcome, Refuse vs Perform, Injective Renaming, and Two Cost Measures. ObstructionReadings imports IdentificationObstruction: LoopFree is its Legal read on the asserted pairs, St.identify uses its merge, and the identification case of m1_iff_m2_of_loopFree is its identification_obstructed_iff (merge_eq_merge, merge_self_left, merge_self_right are used as stated there).
- `DER-147` (derives; DERIVED): Carrying Maps Along Changes Without Removal, Persisting Obstructions, and the Split Number. Imports IdentificationObstruction: Legal, Image, merge, identification_obstructed_iff, identification_legal_iff.
