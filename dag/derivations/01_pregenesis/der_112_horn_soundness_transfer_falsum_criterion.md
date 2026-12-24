---
id: "DER-112"
code: "L57-HORN-SOUNDNESS-TRANSFER-FALSUM-CRITERION"
title: "Horn-Clause Soundness Transfer: Falsum Criterion and Identity-Atom Countermodel"
stage: "01_pregenesis"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
uuid: "68d62624-1d6a-5cf9-9df2-83c7560e5b6d"
spine_rung: "2"
dag_layer: "1_PRE_SEAL_MARK_AND_TORSOR"
parents:
  - "OWE-01"
  - "DER-01"
children:
  - "OWE-45"
ledger_rows:
  - "N03"
lean_module: "HornSoundnessTransfer"
lean_file: "fm/lean/Math/Logic/HornSoundnessTransfer.lean"
receipt: "dag/derivations/01_pregenesis/evidence_lean_receipts_horn_soundness_transfer_verification.json"
lean_theorems:
  - "diagonal_atoms"
  - "head_true_on_full"
  - "full_models_of_no_falsum"
  - "xx_clause_holds_iff"
  - "has_falsum_entails_irrefl"
  - "transfers_iff_entails_irrefl"
  - "transfers_iff_has_falsum"
  - "entails_irrefl_iff_has_falsum"
  - "atom_head_does_not_transfer"
  - "transfer_fixtures"
  - "pure_one_point_full_implies_two_point_full"
  - "pure_above_point_iff_has_falsum"
  - "pure_above_point_iff_entails_irrefl"
  - "pure_above_point_fixtures"
  - "forcesSingleton_holds_iff"
  - "forces_singleton_irrefl_of_two_points"
  - "transfers_above_point_of_entails_forces_singleton"
  - "forces_singleton_transfers_above_point"
  - "forces_singleton_not_entails_irrefl"
  - "forces_singleton_not_pure"
  - "forces_singleton_countermodel"
  - "forcesSingleton_holds_iff_of_decidableEq"
  - "transfers_above_point_iff"
  - "transfers_above_point_imp_entails_forces_singleton"
  - "bool_converse_fixture"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_horn_soundness_transfer_mutations.rs"
  - "code/rust/tests/spine/distinction.rs"
rust_oracle: "code/rust/math/information_theory/distinction.rs"
test_tiers:
  unit: "code/rust/tests/spine/distinction.rs"
  integration: "code/rust/tests/spine/distinction.rs"
  e2e: "code/rust/tests/spine/distinction.rs"
  mutation: "code/rust/checks/checks_g10/tests/test_horn_soundness_transfer_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-112: Horn-Clause Soundness Transfer: Falsum Criterion and Identity-Atom Countermodel

- **Statement** Characterizes when a finite Horn theory over binary difference clauses transfers from two-point irreflexive models (`transfers_iff_has_falsum`, `entails_irrefl_iff_has_falsum`): soundness transfers downward to one-point collapses iff the theory contains a `falsum` / `entails_irrefl` clause forcing the diagonal atom to fail. Above the one-point collapse threshold (`forces_singleton_transfers_above_point`), atomic-head clauses alone fail transfer (`atom_head_does_not_transfer`), while `forcesSingleton` characterizes singleton-forbidding rules under `DecidableEq` (`transfers_above_point_iff`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` (`OWE-01`), extending `DER-01`. Holds for finite Horn clause sets over binary difference atoms; decidable-equality converse uses `DecidableEq` explicitly (`forcesSingleton_holds_iff_of_decidableEq`).

- **Discharges / Extends** Establishes the exact falsum criterion for Horn-clause transfer across point collapse and above-point transfer, feeding open non-Horn / constructive extension bounds in `OWE-45`.

- **Counterexamples / Excluded Scope** Theories lacking a falsum head satisfy the one-point full model (`full_models_of_no_falsum`) and therefore fail to transfer irreflexivity (`atom_head_does_not_transfer`); `forces_singleton_countermodel` separates `forcesSingleton` from pure clauses and `entails_irrefl`. General open clauses remain under `OWE-45`.

- **Lean / Rust / Receipt Pointers** [HornSoundnessTransfer Lean](../../../fm/lean/Math/Logic/HornSoundnessTransfer.lean) · [Lean receipt](evidence_lean_receipts_horn_soundness_transfer_verification.json) · [Rust primitive check](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs) · [Rust mutation tests](../../../code/rust/checks/checks_g10/tests/test_horn_soundness_transfer_mutations.rs) · [Rust spine distinction tests](../../../code/rust/tests/spine/distinction.rs)

countermodel: Any pure Horn theory without a falsum clause holds trivially in the one-point full relation (`full_models_of_no_falsum`), failing irreflexivity transfer (`atom_head_does_not_transfer`); `forces_singleton_countermodel` separates singleton exclusion from `entails_irrefl`.

obstructs: Pure atomic-head Horn clauses without falsum or explicit singleton-exclusion constraints cannot rule out degenerate one-point models.

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-112` (`L57-HORN-SOUNDNESS-TRANSFER-FALSUM-CRITERION`), bucket `DERIVED`, status `LEAN4_AND_PYTHON_VERIFIED`, DAG layer `1_PRE_SEAL_MARK_AND_TORSOR`. In `../08_spine/codex_spine.md` it is a derived node of rung 2 (Distinction).

- **Layer of the claim**: structural obstruction over one chosen two-variable Horn grammar (the layer named in the DAG statement). No operational specification and no performed witnessing is stated.
- **Source**: Core-only reconstruction of `19L57G1@217130a:research/s9_obligations/lean/S9Obligations/AxiomLattice.lean`. The module imports `PrimitiveDifference` (DER-01) and uses its `Irrefl` and `irrefl_witness_ne`.

### 1.2 Statement as registered in the DAG

The statement field of the node in `dag/derivation_dag.json`, verbatim:

> In fm/lean/Math/Logic/HornSoundnessTransfer.lean (core-only reconstruction of 19L57G1@217130a:research/s9_obligations/lean/S9Obligations/AxiomLattice.lean; structural obstruction over one chosen two-variable Horn grammar with atoms r x x, r x y, r y x, r y y and an optional identity atom x = y, clause sets as lists): a clause set transfers (every model on every type relates only non-identical points) iff it entails irreflexivity iff it contains a falsum-headed clause (transfers_iff_entails_irrefl, transfers_iff_has_falsum, entails_irrefl_iff_has_falsum), with the full relation on a one-point type as countermodel for sets without a falsum clause (full_models_of_no_falsum) and no single atom-headed clause transferring (atom_head_does_not_transfer). For pure sets (no identity atom), transfer above the point (types with two distinct points) iff a falsum clause iff entails irreflexivity, through one-point full implies two-point full (pure_one_point_full_implies_two_point_full, pure_above_point_iff_has_falsum, pure_above_point_iff_entails_irrefl). Negative fixtures, decided: transfer_fixtures, pure_above_point_fixtures; the clause r x x -> x = y transfers above the point yet has a reflexive one-point model, so it neither entails irreflexivity nor transfers on all types and is not pure (forces_singleton_countermodel), so the pure hypothesis cannot be dropped. Above-point identification: sets whose models all satisfy r x x -> x = y transfer above the point (transfers_above_point_of_entails_forces_singleton); the converse is carried only with an explicit DecidableEq instance on the carrier (transfers_above_point_imp_entails_forces_singleton, bool_converse_fixture), named as an admission and not refuted without it. Differences from the source: transfers is stated as a separate definition whose equivalence with entailing irreflexivity is carried by irrefl_witness_ne; dotted legacy predicates become plain functions; the finite sweep table over carriers 1 to 4 is not carried. OPEN: the converse without DecidableEq; grammars beyond two variables.

### 1.3 What is supplied

Admissions named on the node and the owed node that provides each (admissions catalog of the DAG):

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).

Supplied in the statements themselves, without a catalog key:

- The grammar: two variables `x`, `y`; atoms `r x x`, `r x y`, `r y x`, `r y y` and an optional identity atom `x = y`; a clause is a list of body atoms with a head that is an atom or falsum; a clause set is a list of clauses.
- `DecidableEq` on the carrier, as an explicit instance argument of the converse `transfers_above_point_imp_entails_forces_singleton` and of `forcesSingleton_holds_iff_of_decidableEq`. The DAG statement names it as an admission (OWE-45 is the open converse without it).
- Purity (no identity atom in body or head) as a hypothesis of the above-point criterion.

### 1.4 Definitions

- `Holds r phi`: every clause of `phi` holds of the relation `r` for all values of `x`, `y`.
- `Transfers phi := ∀ (α : Type) (r : α → α → Prop) (a b : α), Holds r phi → r a b → a ≠ b`: every model on every type relates only non-identical points.
- `TransfersAbovePoint phi`: the same over types with two distinct points (`∃ u v : α, u ≠ v`).
- `EntailsIrrefl phi := ∀ α r, Holds r phi → Irrefl r`.
- `HasFalsumClause phi := ∃ c ∈ phi, c.head = .falsum`; `Pure phi`: no clause has the identity atom in its body or as its head.
- `full α` is the full relation; `irreflClause` is `r x x → ⊥`; `forcesSingleton` is `r x x → x = y`.

### 1.5 Results

1. **Falsum criterion.** For every clause set: `Transfers phi ↔ EntailsIrrefl phi` (`transfers_iff_entails_irrefl`), `Transfers phi ↔ HasFalsumClause phi` (`transfers_iff_has_falsum`), and `EntailsIrrefl phi ↔ HasFalsumClause phi` (`entails_irrefl_iff_has_falsum`). The direction from a falsum clause is `has_falsum_entails_irrefl`.
2. **The countermodel.** For a set without a falsum clause the full relation on a one-point type is a model (`full_models_of_no_falsum`, with `diagonal_atoms`, `head_true_on_full`, `xx_clause_holds_iff`), and it relates a point to itself. No single atom-headed clause transfers (`atom_head_does_not_transfer`).
3. **Above the point, for pure sets.** If `phi` is pure: `TransfersAbovePoint phi ↔ HasFalsumClause phi` and `TransfersAbovePoint phi ↔ EntailsIrrefl phi` (`pure_above_point_iff_has_falsum`, `pure_above_point_iff_entails_irrefl`), through: a pure set modelled by the full relation on one point is modelled by the full relation on two points (`pure_one_point_full_implies_two_point_full`).
4. **The pure hypothesis is used.** The clause `r x x → x = y` transfers above the point, has a reflexive one-point model, does not entail irreflexivity, does not transfer on all types, and is not pure (`forces_singleton_countermodel`, with `forces_singleton_transfers_above_point`, `forces_singleton_not_entails_irrefl`, `forces_singleton_not_pure`, `forcesSingleton_holds_iff`, `forces_singleton_irrefl_of_two_points`).
5. **Above-point identification.** Sets whose models all satisfy `r x x → x = y` transfer above the point (`transfers_above_point_of_entails_forces_singleton`); `transfers_above_point_iff` restates above-point transfer as irreflexivity of every model on a type with two distinct points. The converse is carried with an explicit `DecidableEq` instance on the carrier (`transfers_above_point_imp_entails_forces_singleton`, `forcesSingleton_holds_iff_of_decidableEq`, `bool_converse_fixture`).
6. **Decided fixtures.** `transfer_fixtures` and `pure_above_point_fixtures` list clause sets that transfer and that do not.

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** Within the chosen grammar, items 1 to 4 hold with no hypothesis beyond purity where written. The obstruction is: a clause set of this grammar without a falsum-headed clause cannot force its models to relate only distinct points, and the witness is the full relation on one point.

**Admitted.** The grammar (two variables, the five atoms, list-shaped clause sets), purity where named, and `DecidableEq` on the carrier for the converse of item 5.

### 1.7 What this node does not show

- **OPEN:** the converse of item 5 without `DecidableEq` (OWE-45). It is not refuted without the instance; it is not carried.
- **OPEN:** grammars beyond two variables. The criterion is stated for the chosen grammar only.
- Differences from the source, as the DAG statement lists: `Transfers` is a separate definition whose equivalence with entailing irreflexivity is carried through `irrefl_witness_ne`; dotted legacy predicates become plain functions; the finite sweep table over carriers 1 to 4 is not carried.
- No minimum is claimed: "contains a falsum-headed clause" is a criterion, and no count of clauses or atoms is bounded.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `HornSoundnessTransfer`, file `fm/lean/Math/Logic/HornSoundnessTransfer.lean`.
- **Imports**: `PrimitiveDifference`. No Mathlib.
- **Receipt**: `dag/derivations/01_pregenesis/evidence_lean_receipts_horn_soundness_transfer_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`.
- **Source hash in the receipt**: `11a3ca9fd8e5771fb98d79ded530e641188e41d0eba30b3d05fc3f84cdab14f5` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 25 theorems of the module; 25 are bound to this node in the DAG.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module, up to the `:=` that begins each proof.

```lean
theorem transfers_iff_entails_irrefl (phi : ClauseSet) :
    Transfers phi ↔ EntailsIrrefl phi

theorem transfers_iff_has_falsum (phi : ClauseSet) :
    Transfers phi ↔ HasFalsumClause phi

theorem full_models_of_no_falsum (phi : ClauseSet) (α : Type)
    (hf : ¬ HasFalsumClause phi)
    (hid : (∀ c ∈ phi, c.head ≠ .atom .ident) ∨ Subsingleton α) :
    Holds (full α) phi

theorem atom_head_does_not_transfer (c : Clause) (a : Atom)
    (hh : c.head = .atom a) : ¬ Transfers [c]

theorem pure_above_point_iff_has_falsum (phi : ClauseSet) (hp : Pure phi) :
    TransfersAbovePoint phi ↔ HasFalsumClause phi

theorem forces_singleton_countermodel :
    ¬ ClausePure forcesSingleton ∧
    TransfersAbovePoint [forcesSingleton] ∧
    ¬ EntailsIrrefl [forcesSingleton] ∧
    ¬ Transfers [forcesSingleton]

theorem transfers_above_point_of_entails_forces_singleton (phi : ClauseSet)
    (h : ∀ (α : Type) (r : α → α → Prop), Holds r phi → ClauseHolds r forcesSingleton) :
    TransfersAbovePoint phi

theorem transfers_above_point_imp_entails_forces_singleton
    (phi : ClauseSet) (h : TransfersAbovePoint phi) (α : Type) [DecidableEq α]
    (r : α → α → Prop) (hphi : Holds r phi) : ClauseHolds r forcesSingleton
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem bound to this node depends on `Classical.choice` or `sorryAx`.

- **No axioms** (14): `diagonal_atoms`, `head_true_on_full`, `full_models_of_no_falsum`, `has_falsum_entails_irrefl`, `transfers_iff_entails_irrefl`, `transfers_iff_has_falsum`, `entails_irrefl_iff_has_falsum`, `transfer_fixtures`, `pure_one_point_full_implies_two_point_full`, `pure_above_point_iff_has_falsum`, `pure_above_point_iff_entails_irrefl`, `forces_singleton_irrefl_of_two_points`, `forces_singleton_not_pure`, `transfers_above_point_iff`
- **`propext`** (11): `xx_clause_holds_iff`, `atom_head_does_not_transfer`, `pure_above_point_fixtures`, `forcesSingleton_holds_iff`, `transfers_above_point_of_entails_forces_singleton`, `forces_singleton_transfers_above_point`, `forces_singleton_not_entails_irrefl`, `forces_singleton_countermodel`, `forcesSingleton_holds_iff_of_decidableEq`, `transfers_above_point_imp_entails_forces_singleton`, `bool_converse_fixture`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node in the DAG

- `scripts/check_primitive_difference.py`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `tests/test_horn_soundness_transfer_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the finite computations, where present, are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node: a search of `code/` for the module name `HornSoundnessTransfer` finds nothing. The checks that bear on this node are those of 3.1 and the receipt of §2.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a bound theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- `transfer_fixtures` and `pure_above_point_fixtures` are decided positive and negative cases, including the empty clause set and the symmetry clause `r x y → r y x`, which do not transfer.
- `forces_singleton_countermodel` is the control showing the purity hypothesis cannot be dropped.
- `bool_converse_fixture` is the converse of item 5 at the carrier `Bool`.
- Statement mutations: `tests/test_horn_soundness_transfer_mutations.py`; each mutant must fail to compile.

### 4.3 DAG edges

Parents (edges into this node):

- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). Lean 4 core host for the module.
- `DER-01` (derives; DERIVED): Primitive Difference, Soundness Equivalence, and Two-Slot Counterpart Involution. Uses irrefl_witness_ne of the semantic soundness law to relate transfer to entailed irreflexivity.

Children (edges out of this node):

- `OWE-45` (motivates_bridge; OWED): Converse of the above-point identification for Horn clause sets without decidable equality. HornSoundnessTransfer carries the converse only with an explicit DecidableEq instance and leaves the instance-free converse undecided.
