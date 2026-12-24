---
id: "DER-400"
code: "LOCATED-CELL-PRICES-BOOLEAN-COMPREHENSION"
title: "Located Cell Prices: Each of the Four Cells into the Located Reading Is Boolean Comprehension, and the Locatedness Schema Is the Weak Law plus Unique Choice into Bool"
stage: "06_wdp"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
uuid: "68050c3b-ac92-509d-92e4-2ccfc9a28095"
spine_rung: "2"
dag_layer: "1_PRE_SEAL_MARK_AND_TORSOR"
parents:
  - "OWE-01"
  - "DER-103"
  - "DER-90"
  - "DER-331"
children:
  - "OWE-200"
ledger_rows:
  - "N03"
  - "N04"
lean_module: "WitnessedDifference.LocatedCellPrices"
lean_file: "fm/lean/Math/WitnessedDifference/LocatedCellPrices.lean"
receipt: "dag/derivations/06_wdp/evidence/lean_receipts/wdp_located_cell_prices_verification.json"
lean_theorems:
  - "boolComp_em"
  - "boolComp_uniqueChoice"
  - "boolComp_of_em_uniqueChoice"
  - "boolComp_iff"
  - "boolComp_of_decision"
  - "uniqueChoiceBool_iff_decided_readout"
  - "located_of_boolComp"
  - "lvlR_edge"
  - "lvlR_irrefl"
  - "lvlR_read"
  - "lvlS_read"
  - "lvlR_cotrans"
  - "encO_a"
  - "encO_f"
  - "encS_bs"
  - "twoR_irrefl"
  - "encTwo_bc"
  - "cell_bc_bl_em"
  - "char_of_located_lvlR"
  - "char_of_located_lvlS"
  - "cell_a_bl_iff"
  - "cell_bs_bl_iff"
  - "cell_bc_bl_iff"
  - "cell_f_bl_iff"
  - "open_cells_priced"
  - "open_cells_give_em"
  - "bl_iff_located_of_a"
  - "edge_located_iff"
  - "edge_located_schema_em"
  - "sumView_apart"
  - "located_schema_iff_negBoolComp"
  - "negBoolComp_wlem"
  - "negBoolComp_uniqueChoice"
  - "negBoolComp_of_wlem_uniqueChoice"
  - "negBoolComp_iff"
  - "located_schema_iff"
  - "negBoolComp_of_boolComp"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_located_cell_prices_mutations.rs"
  - "code/rust/tests/spine/supply.rs"
rust_oracle: "code/rust/math/information_theory/supply.rs"
test_tiers:
  unit: "code/rust/tests/spine/supply.rs"
  integration: "code/rust/tests/spine/supply.rs"
  e2e: "code/rust/tests/spine/supply.rs"
  mutation: "code/rust/checks/checks_g09/tests/test_located_cell_prices_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-400: Located Cell Prices: Each of the Four Cells into the Located Reading Is Boolean Comprehension, and the Locatedness Schema Is the Weak Law plus Unique Choice into Bool

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-400` (`LOCATED-CELL-PRICES-BOOLEAN-COMPREHENSION`), proposed bucket `DERIVED`, proposed status `LEAN4_AND_PYTHON_VERIFIED`, proposed DAG layer `1_PRE_SEAL_MARK_AND_TORSOR`. Proposed place in `../08_spine/codex_spine.md`: rung 2 (Distinction). Registered in `dag/derivation_dag.json` on 2026-11-12.

- **Result kind**: PRICED.
- **Layer of the claim**: formal distinction. No operational specification and no performed witnessing is stated.
- **Source**: Section A of `lean4/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean` and its statements `edge_located_iff`, `edge_located_schema_em` (check file of the referee answer `dag/derivations/01_pregenesis/involution_primitive_wir_primitive_answer_fable.md`, 2026-11-11), taken over with their proofs. Added and not in the check file: `open_cells_priced`, `boolComp_of_decision`, `uniqueChoiceBool_iff_decided_readout`, `bl_iff_located_of_a`, and the block on the schema of DER-90 (`located_schema_iff_negBoolComp`, `negBoolComp_iff`, `located_schema_iff`). No legacy Lean is reconstructed.
- **Owed node addressed**: OWE-44, by its second discharge route: a core-only Lean theorem relating each cell to a named logical principle. Whether the route's clause "whose status is itself carried" is met is for the DAG owner to rule: the status carried here is the equivalence `boolComp_iff` and nothing about derivability in the host.

### 1.2 Statement proposed for the DAG

Statement as registered in `dag/derivation_dag.json`:

> In fm/lean/Math/WitnessedDifference/LocatedCellPrices.lean (formal distinction only): with EM (excluded middle over Prop), BoolComp (every predicate on every type has a Boolean characteristic function) and UniqueChoiceBool (a total single-valued relation into Bool is the graph of a function) as definitions, BoolComp is EM together with UniqueChoiceBool (boolComp_iff); each of the four implications into reading Bl that DER-103 leaves OPEN, quantified over every Setting, is equivalent to BoolComp (cell_a_bl_iff, cell_bs_bl_iff, cell_bc_bl_iff, cell_f_bl_iff, jointly open_cells_priced); UniqueChoiceBool is a Boolean readout of the decided propositions (uniqueChoiceBool_iff_decided_readout); the least relation on a pair is located exactly when identity with each endpoint has a Boolean characteristic function (edge_located_iff) and that, asked of every carrier with two distinct points, gives EM (edge_located_schema_em); locatedness of every observer apartness of DER-90 is equivalent to the weak law together with UniqueChoiceBool (located_schema_iff). PRICED, not derived free, not refuted; no statement that the principles lack a derivation in the host.

### 1.3 What is supplied

Admission named for the node and the owed node that provides it:

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).

Supplied in the statements themselves, without a catalog key:

- The host `Bool`, into which every locating function maps.
- The signature `Setting` and the readings of DER-103; the observers `DiffObs` of DER-90.
- The three principles `EM`, `BoolComp`, `UniqueChoiceBool` and `NegBoolComp` as definitions. Each occurs only as one side of an equivalence, as the conclusion of an implication, or as a hypothesis named in the statement.

### 1.4 Definitions

- `EM : Prop := ∀ P : Prop, P ∨ ¬ P`
- `BoolComp : Prop := ∀ (X : Type) (p : X → Prop), ∃ f : X → Bool, ∀ x, p x ↔ f x = true`
- `UniqueChoiceBool : Prop := ∀ (X : Type) (R : X → Bool → Prop), (∀ x, ∃ b, R x b) → (∀ x b b', R x b → R x b' → b = b') → ∃ f : X → Bool, ∀ x, R x (f x)`
- `NegBoolComp : Prop := ∀ (X : Type) (p : X → Prop), ∃ f : X → Bool, ∀ x, ¬ p x ↔ f x = true`
- `DecidedProp : Type := { P : Prop // P = True ∨ P = False }`
- `Located r := ∃ f : X → X → Bool, ∀ x y, r x y ↔ f x y = true` (DER-90); `Bl S := A S ∧ Located S.r` (DER-103).
- Encoding settings: `encO p` and `encS p` on the carrier `X ⊕ Bool` with the level relations `lvlR p u v := ¬ lvl p u ∧ lvl p v` and its symmetric closure; `encTwo P` on `Fin 2` with `twoR P`.

### 1.5 Results

1. **Boolean comprehension splits.** `BoolComp ↔ EM ∧ UniqueChoiceBool` (`boolComp_iff`).
2. **The four cells are priced.** For each of A, Bs, Bc, F: the implication into Bl over every `Setting` is equivalent to `BoolComp` (`cell_a_bl_iff`, `cell_bs_bl_iff`, `cell_bc_bl_iff`, `cell_f_bl_iff`), hence to `EM ∧ UniqueChoiceBool` (`open_cells_priced`), and each gives `EM` (`open_cells_give_em`). The direction from a cell to comprehension reads a predicate `p` back from a locating function of the encoding relation; for Bc, excluded middle is first extracted from the cell on the two-point carrier (`cell_bc_bl_em`) and then used for cotransitivity of the encoding relation.
3. **Where the price sits.** `UniqueChoiceBool` is equivalent to a Boolean readout of the decided propositions (`uniqueChoiceBool_iff_decided_readout`). A decision procedure for every proposition, given as data, gives `BoolComp` (`boolComp_of_decision`). At one setting with reading A, Bl is locatedness of that setting's relation (`bl_iff_located_of_a`).
4. **The least relation.** `Located (edge a b)` holds exactly when identity with `a` and identity with `b` have Boolean characteristic functions (`edge_located_iff`); over every carrier and every pair of distinct points this gives `EM` (`edge_located_schema_em`).
5. **The schema of DER-90.** Locatedness of every observer apartness is `NegBoolComp` (`located_schema_iff_negBoolComp`), which is `WLEM ∧ UniqueChoiceBool` (`negBoolComp_iff`); so the schema is `WLEM ∧ UniqueChoiceBool` (`located_schema_iff`). `BoolComp` gives `NegBoolComp` (`negBoolComp_of_boolComp`).

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** Given the host `Bool`, the signature of DER-103 and the observers of DER-90: the equivalences of §1.5. The four cells are equivalent to one another and to `EM ∧ UniqueChoiceBool`; the schema of DER-90 is equivalent to `WLEM ∧ UniqueChoiceBool`.

**Admitted.** Nothing is assumed silently. The principles are prices: no theorem of the module has one of them as a hypothesis except where the statement names it.

### 1.7 What this node does not show

- **PRICED, not derived.** No cell is derived free, and none is refuted.
- **OPEN (proposed OWE-200):** nothing here says that `EM`, `UniqueChoiceBool` or `BoolComp` lacks a derivation in Lean core without choice. That is a statement about the host and is not a Lean theorem of this module. The cells must therefore not be labelled independent.
- No statement about a single non-decidable setting beyond `bl_iff_located_of_a`.
- No minimum or lower bound is claimed.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.LocatedCellPrices`, file `fm/lean/Math/WitnessedDifference/LocatedCellPrices.lean`.
- **Imports**: `WitnessedDifference.PointingFloor`. No Mathlib.
- **Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_located_cell_prices_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`. Generated and then checked with `--verify-receipt` on 2026-11-12.
- **Source hash in the receipt**: `2b4854e8053c3d53ebbc12479bd10ce2a1efaed3f9c9e1012186d34123c01c48` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 37 theorems of the module; all 37 are listed in the front matter.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module by script, up to the `:=` (or the first pattern-matching arm) that begins each proof.

```lean
theorem boolComp_iff : BoolComp ↔ EM ∧ UniqueChoiceBool

theorem cell_a_bl_iff : (∀ S : Setting, A S → Bl S) ↔ BoolComp

theorem cell_bs_bl_iff : (∀ S : Setting, Bs S → Bl S) ↔ BoolComp

theorem cell_bc_bl_iff : (∀ S : Setting, Bc S → Bl S) ↔ BoolComp

theorem cell_f_bl_iff : (∀ S : Setting, F S → Bl S) ↔ BoolComp

theorem open_cells_priced :
    ((∀ S : Setting, A S → Bl S) ↔ EM ∧ UniqueChoiceBool) ∧
    ((∀ S : Setting, Bs S → Bl S) ↔ EM ∧ UniqueChoiceBool) ∧
    ((∀ S : Setting, Bc S → Bl S) ↔ EM ∧ UniqueChoiceBool) ∧
    ((∀ S : Setting, F S → Bl S) ↔ EM ∧ UniqueChoiceBool)

theorem uniqueChoiceBool_iff_decided_readout :
    UniqueChoiceBool ↔ ∃ g : DecidedProp → Bool, ∀ x : DecidedProp, x.1 ↔ g x = true

theorem boolComp_of_decision (d : ∀ P : Prop, Decidable P) : BoolComp

theorem bl_iff_located_of_a (S : Setting) (hA : A S) : Bl S ↔ Located S.r

theorem edge_located_iff {X : Type} (a b : X) :
    Located (edge a b) ↔
      (∃ f : X → Bool, ∀ x, x = a ↔ f x = true) ∧ (∃ g : X → Bool, ∀ y, y = b ↔ g y = true)

theorem edge_located_schema_em
    (h : ∀ (X : Type) (a b : X), a ≠ b → Located (edge a b)) : EM

theorem located_schema_iff_negBoolComp :
    (∀ (X R : Type) (O : DiffObs X R), Located (obsApart O)) ↔ NegBoolComp

theorem negBoolComp_iff : NegBoolComp ↔ WLEM ∧ UniqueChoiceBool

theorem located_schema_iff :
    (∀ (X R : Type) (O : DiffObs X R), Located (obsApart O)) ↔ WLEM ∧ UniqueChoiceBool
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem of the module depends on `Classical.choice` or `sorryAx`.

- **No axioms** (29): `boolComp_em`, `boolComp_uniqueChoice`, `boolComp_of_em_uniqueChoice`, `boolComp_iff`, `boolComp_of_decision`, `located_of_boolComp`, `lvlR_edge`, `lvlR_irrefl`, `lvlR_read`, `lvlS_read`, `lvlR_cotrans`, `encO_a`, `encO_f`, `encS_bs`, `char_of_located_lvlR`, `char_of_located_lvlS`, `cell_a_bl_iff`, `cell_bs_bl_iff`, `cell_f_bl_iff`, `bl_iff_located_of_a`, `edge_located_iff`, `sumView_apart`, `located_schema_iff_negBoolComp`, `negBoolComp_wlem`, `negBoolComp_uniqueChoice`, `negBoolComp_of_wlem_uniqueChoice`, `negBoolComp_iff`, `located_schema_iff`, `negBoolComp_of_boolComp`
- **`propext`** (8): `uniqueChoiceBool_iff_decided_readout`, `twoR_irrefl`, `encTwo_bc`, `cell_bc_bl_em`, `cell_bc_bl_iff`, `open_cells_priced`, `open_cells_give_em`, `edge_located_schema_em`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node

- `scripts/check_primitive_difference.py --module WitnessedDifference.LocatedCellPrices`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `tests/test_located_cell_prices_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`. Run on 2026-11-12: the original compiles and every mutant fails.
- Rust, finite instances only: `der_400` in `code/rust/math/information_theory/supply.rs`, tests `der_400_*` in `code/rust/tests/spine/supply.rs`: the four cells and locatedness on every setting with at most 3 points; the encodings `encO`, `encS`, `encTwo` and the read-back of a predicate from a locating table for predicates on at most 4 points; a finite instance of unique choice into `Bool`; `edge_located_iff` on at most 4 points. Run with `cargo test --test spine_supply`. On a finite carrier every relation is decidable, so these checks say nothing about the logical principles over arbitrary types; the Lean module is the derivation.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the Rust computations are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node. The checks that bear on this node are those of 3.1 and the receipt of §2. Until the node is registered in `dag/derivation_dag.json` the audit cannot match this paper's id.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a listed theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- `bl_iff_located_of_a` shows that at one setting the cell is only the locating function; the price is in the quantification over every setting.
- On decidable relations the cells hold outright (`bl_iff_a_of_decidable` and `no_dec_cm_*` of DER-103); the Rust mirror checks this on every setting with at most 3 points.
- Statement mutations: `tests/test_located_cell_prices_mutations.py`, 7 mutants (among them: pricing a cell by `EM` alone, `BoolComp ↔ EM`, pricing the schema of DER-90 by `EM`); each must fail to compile.

### 4.3 DAG edges (proposed)

Parents (edges into this node):

- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). Lean core host admission S0 for the core-only module.
- `DER-103` (derives; DERIVED): Nine Readings of One Primitive Difference: Implication Matrix with Four OPEN Located Cells. Uses `Setting`, the readings `A`, `Bs`, `Bc`, `Bl`, `F`, `Irrefl` and `cotrans_auto_on_two`; prices the four cells that node leaves OPEN.
- `DER-90` (derives; DERIVED): Apartness Schema Prices: Cotransitivity is WLEM, Stability is DNE, Locatedness Implies WLEM. Uses `Located`, `Cotrans`, `WLEM`, `DiffObs`, `obsApart`, `ZeroRel`, `viewObs`; prices the locatedness schema whose converse that node records as open.
- `DER-331` (derives; DERIVED): The Pointing Floor: the Least Relation on a Supplied Pair, Two Independence Pairs, and Reading A from One Occurrence Token with Unshared Ends. Uses `edge`, the least relation on a pair.

Children (edges out of this node):

- `OWE-200` (motivates_bridge; proposed OWED): Host status of the pricing principles: no carried statement that `UniqueChoiceBool`, `UniqueChoice`, `EM` or `BoolComp` lacks a core derivation.
