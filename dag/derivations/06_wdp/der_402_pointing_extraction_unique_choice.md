---
id: "DER-402"
code: "POINTING-EXTRACTION-UNIQUE-CHOICE"
title: "Pointing Extraction: Producing the Pointing of a Single-Edge Relation as Data Is Unique Choice, and Costs Nothing from a One-Occurrence Quiver or an Enumerated Boolean Table"
stage: "06_wdp"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
uuid: "d2ac790c-d930-5e8d-9ad7-baf2893d43a7"
spine_rung: "1"
dag_layer: "1_PRE_SEAL_MARK_AND_TORSOR"
parents:
  - "OWE-01"
  - "DER-331"
  - "DER-103"
  - "DER-400"
children:
  - "OWE-202"
  - "OWE-200"
ledger_rows:
  - "N03"
  - "N05"
lean_module: "WitnessedDifference.PointingExtraction"
lean_file: "fm/lean/Math/WitnessedDifference/PointingExtraction.lean"
receipt: "dag/derivations/06_wdp/evidence/lean_receipts/wdp_pointing_extraction_verification.json"
lean_theorems:
  - "singleEdge_irrefl"
  - "singleEdge_pair_unique"
  - "singleEdge_edge"
  - "pointingExtraction_of_uniqueChoice"
  - "optR_singleEdge"
  - "getSome_spec"
  - "uniqueChoice_of_pointingExtraction"
  - "pointingExtraction_iff_uniqueChoice"
  - "uniqueChoice_bool"
  - "one_occurrence_pointing"
  - "one_occurrence_singleEdge_iff"
  - "mem_pairs"
  - "firstEdge_finds"
  - "firstEdge_is_pointing"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_pointing_extraction_mutations.rs"
  - "code/rust/tests/spine/supply.rs"
rust_oracle: "code/rust/math/information_theory/supply.rs"
test_tiers:
  unit: "code/rust/tests/spine/supply.rs"
  integration: "code/rust/tests/spine/supply.rs"
  e2e: "code/rust/tests/spine/supply.rs"
  mutation: "code/rust/checks/checks_g09/tests/test_pointing_extraction_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-402: Pointing Extraction: Producing the Pointing of a Single-Edge Relation as Data Is Unique Choice, and Costs Nothing from a One-Occurrence Quiver or an Enumerated Boolean Table

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-402` (`POINTING-EXTRACTION-UNIQUE-CHOICE`), proposed bucket `DERIVED`, proposed status `LEAN4_AND_PYTHON_VERIFIED`, proposed DAG layer `1_PRE_SEAL_MARK_AND_TORSOR`. Proposed place in `../08_spine/codex_spine.md`: rung 1 (Floor). Registered in `dag/derivation_dag.json` on 2026-11-12.

- **Result kind**: PRICED.
- **Layer of the claim**: formal distinction. No operational specification and no performed witnessing is stated.
- **Source**: New statements, core only. No legacy Lean is reconstructed.
- **Owed node addressed**: None. It answers the rung 1 item "the pointing as data extracted from a single edge" by a price.

### 1.2 Statement proposed for the DAG

Statement as registered in `dag/derivation_dag.json`:

> In fm/lean/Math/WitnessedDifference/PointingExtraction.lean (formal distinction only): a relation is single-edge when it relates exactly one ordered pair of distinct points (SingleEdge, a proposition); such a relation is irreflexive and its pair is unique (singleEdge_irrefl, singleEdge_pair_unique). PointingExtraction (on every carrier, a function from single-edge relations to a related ordered pair) is equivalent to UniqueChoice (a total single-valued relation between two types is the graph of a function) (pointingExtraction_iff_uniqueChoice), and UniqueChoice gives UniqueChoiceBool (uniqueChoice_bool). Nothing is paid when the relation comes from a quiver with one occurrence, whose relation relates exactly the pair of its two end values (one_occurrence_pointing, one_occurrence_singleEdge_iff), or from a Boolean table on a carrier with a supplied enumeration, where a search returns the pair (firstEdge_finds, firstEdge_is_pointing). PRICED; the pointing is not produced as data from a proposition-valued single-edge relation; no statement that unique choice lacks a derivation in the host.

### 1.3 What is supplied

Admission named for the node and the owed node that provides it:

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).

Supplied in the statements themselves, without a catalog key:

- `UniqueChoice` and `PointingExtraction` as definitions; each occurs only as one side of an equivalence or as a named hypothesis.
- In the cases where nothing is paid: the two end maps of a one-occurrence quiver, or a Boolean table together with a list enumerating the carrier.

### 1.4 Definitions

- `SingleEdge r : Prop := ∃ a b : X, a ≠ b ∧ ∀ x y, r x y ↔ x = a ∧ y = b`
- `UniqueChoice : Prop := ∀ (X Y : Type) (R : X → Y → Prop), (∀ x, ∃ y, R x y) → (∀ x y y', R x y → R x y' → y = y') → ∃ f : X → Y, ∀ x, R x (f x)`
- `PointingExtraction : Prop := ∀ X : Type, ∃ pt : { r : X → X → Prop // SingleEdge r } → X × X, ∀ r : { r : X → X → Prop // SingleEdge r }, r.1 (pt r).1 (pt r).2`
- `optR R x` on `Option Y`: `u = none ∧ ∃ y, v = some y ∧ R x y`; `getSome v h` returns the value of an option known to be a `some`, the `none` case being closed by the proposition with no default value.
- `pairs l` and `firstEdge g l := (pairs l).find? fun p => g p.1 p.2`.

### 1.5 Results

1. **Single-edge relations.** `singleEdge_irrefl`, `singleEdge_pair_unique`, `singleEdge_edge`.
2. **The price.** `pointingExtraction_iff_uniqueChoice`. From unique choice: the relation "`p` is a related pair of `r`" is total and single-valued on single-edge relations (`pointingExtraction_of_uniqueChoice`). From extraction: for a total single-valued `R : X → Y → Prop`, the relation `optR R x` on `Option Y` is single-edge, and the second component of its pointing is a `some` whose value is the chosen `y` (`optR_singleEdge`, `getSome_spec`, `uniqueChoice_of_pointingExtraction`). `uniqueChoice_bool`.
3. **Where nothing is paid.** `one_occurrence_pointing`, `one_occurrence_singleEdge_iff`: with the occurrence first, the pointing is the pair of end values. `firstEdge_finds`, `firstEdge_is_pointing`: for a Boolean table on an enumerated carrier, search returns it.

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** Given the host: extraction of the pointing as a function, over every carrier, is the same principle as unique choice.

**Admitted.** Nothing is assumed silently. In the two cases where nothing is paid, the data that make it so are supplied: the end maps, or the table and the enumeration.

### 1.7 What this node does not show

- **PRICED, not derived.** The pointing is not produced as data from a single-edge relation given only as a proposition-valued relation.
- **OPEN (proposed OWE-200):** nothing here says that `UniqueChoice` lacks a derivation in Lean core without choice.
- **OPEN (proposed OWE-202):** the unordered case is not treated. `direction_not_recovered` of DER-331 covers the loss of direction and is not restated.
- The equivalence is for the schema over every carrier. No price is stated for extraction on one fixed carrier.
- No minimum or lower bound is claimed.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.PointingExtraction`, file `fm/lean/Math/WitnessedDifference/PointingExtraction.lean`.
- **Imports**: `WitnessedDifference.LocatedCellPrices`. No Mathlib.
- **Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_pointing_extraction_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`. Generated and then checked with `--verify-receipt` on 2026-11-12.
- **Source hash in the receipt**: `9a7c728b7798f447a066e31e5a5a0d94c9ae10c011c1b9e7ce9f61618727f5da` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 14 theorems of the module; all 14 are listed in the front matter.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module by script, up to the `:=` (or the first pattern-matching arm) that begins each proof.

```lean
theorem singleEdge_irrefl {X : Type} (r : X → X → Prop) (h : SingleEdge r) : Irrefl r

theorem singleEdge_pair_unique {X : Type} (r : X → X → Prop) (h : SingleEdge r)
    (a b a' b' : X) (h1 : r a b) (h2 : r a' b') : a = a' ∧ b = b'

theorem pointingExtraction_of_uniqueChoice : UniqueChoice → PointingExtraction

theorem optR_singleEdge {X Y : Type} (R : X → Y → Prop) (htot : ∀ x, ∃ y, R x y)
    (huniq : ∀ x y y', R x y → R x y' → y = y') (x : X) : SingleEdge (optR R x)

theorem getSome_spec {Y : Type} (v : Option Y) (h : ∃ y, v = some y) :
    v = some (getSome v h)

theorem uniqueChoice_of_pointingExtraction : PointingExtraction → UniqueChoice

theorem pointingExtraction_iff_uniqueChoice : PointingExtraction ↔ UniqueChoice

theorem uniqueChoice_bool : UniqueChoice → UniqueChoiceBool

theorem one_occurrence_pointing {V : Type} (s t : Unit → V) (x y : V) :
    qRel s t x y ↔ x = s () ∧ y = t ()

theorem one_occurrence_singleEdge_iff {V : Type} (s t : Unit → V) :
    SingleEdge (qRel s t) ↔ s () ≠ t ()

theorem firstEdge_finds {X : Type} (g : X → X → Bool) (l : List X) (hl : ∀ x, x ∈ l)
    (h : ∃ a b, g a b = true) : ∃ p, firstEdge g l = some p ∧ g p.1 p.2 = true

theorem firstEdge_is_pointing {X : Type} (g : X → X → Bool) (l : List X) (hl : ∀ x, x ∈ l)
    (a b : X) (hs : ∀ x y, g x y = true ↔ x = a ∧ y = b) : firstEdge g l = some (a, b)
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `Quot.sound`, `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem of the module depends on `Classical.choice` or `sorryAx`.

- **No axioms** (11): `singleEdge_irrefl`, `singleEdge_pair_unique`, `singleEdge_edge`, `pointingExtraction_of_uniqueChoice`, `optR_singleEdge`, `getSome_spec`, `uniqueChoice_of_pointingExtraction`, `pointingExtraction_iff_uniqueChoice`, `uniqueChoice_bool`, `one_occurrence_pointing`, `one_occurrence_singleEdge_iff`
- **`Quot.sound`, `propext`** (3): `mem_pairs`, `firstEdge_finds`, `firstEdge_is_pointing`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node

- `scripts/check_primitive_difference.py --module WitnessedDifference.PointingExtraction`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `tests/test_pointing_extraction_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`. Run on 2026-11-12: the original compiles and every mutant fails.
- Rust, finite instances only: `der_402` in `code/rust/math/information_theory/supply.rs`, tests `der_402_*`: `firstEdge` on every relation with at most 3 points under every enumeration order; one-occurrence quivers on at most 4 points; the `optR` and `getSome` construction on rows over at most 4 values. The equivalence with unique choice is over every type and is not mirrored. Run with `cargo test --test spine_supply`. On a finite carrier every relation is decidable, so these checks say nothing about the logical principles over arbitrary types; the Lean module is the derivation.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the Rust computations are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node. The checks that bear on this node are those of 3.1 and the receipt of §2. Until the node is registered in `dag/derivation_dag.json` the audit cannot match this paper's id.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a listed theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `Quot.sound`, `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- `one_occurrence_singleEdge_iff`: a one-occurrence quiver whose ends coincide is not single-edge.
- The Rust test `der_402_mutation_two_edges_depend_on_order` shows that without the single-edge hypothesis the search result depends on the enumeration order.
- Statement mutations: `tests/test_pointing_extraction_mutations.py`, 6 mutants (among them: `SingleEdge` allowing a loop, pricing by `UniqueChoiceBool`, the search returning the reversed pair); each must fail to compile.

### 4.3 DAG edges (proposed)

Parents (edges into this node):

- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). Lean core host admission S0 for the core-only module.
- `DER-331` (derives; DERIVED): The Pointing Floor: the Least Relation on a Supplied Pair, Two Independence Pairs, and Reading A from One Occurrence Token with Unshared Ends. Uses `edge`, `qRel`; prices the step that node records as open after `pointing_of_single_edge`.
- `DER-103` (derives; DERIVED): Nine Readings of One Primitive Difference: Implication Matrix with Four OPEN Located Cells. Uses `Irrefl`.
- `DER-400` (derives; proposed): Proposed node of this slice. Uses `UniqueChoiceBool` for `uniqueChoice_bool`.

Children (edges out of this node):

- `OWE-202` (motivates_bridge; proposed OWED): Pointing extraction for an unordered single pair (a symmetric relation with one unordered pair) is not priced.
- `OWE-200` (motivates_bridge; proposed OWED): Host status of the pricing principles, shared with DER-400.
