---
id: "DER-124"
code: "L57-REGIME4-UNCOLLAPSE-MENTION-FLOOR"
title: "Regime4 Uncollapse by Mention, Re-collapse Against Requirements, Family Criterion and Genesis Two-Item Floor"
stage: "06_wdp"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
uuid: "04150f75-e3f8-545a-919f-d026e7ac2c28"
spine_rung: "2"
dag_layer: "3_POST_SEAL_SEPARATION_AND_RETENTION"
parents:
  - "DER-105"
  - "DER-06"
  - "DER-07"
  - "DER-08"
  - "OWE-01"
  - "OWE-04"
  - "OWE-03"
children: []
ledger_rows:
  - "N12"
  - "N17"
lean_module: "WitnessedDifference.Regime4Uncollapse"
lean_file: "fm/lean/WitnessedDifference/Regime4Uncollapse.lean"
receipt: "dag/derivations/06_wdp/evidence/lean_receipts/wdp_regime4_uncollapse_verification.json"
lean_theorems:
  - "collapsed4_self"
  - "applyDelta4_nil"
  - "applyDelta4_cons"
  - "mem_plug4_args"
  - "hole_reflects4"
  - "plug4_inj_datum"
  - "slotsOk_of_derivable"
  - "applyItem4_newDatum_eq"
  - "applyItem4_newForm_eq"
  - "applyItem4_newInst_eq"
  - "wf4_applyItem4"
  - "wf4_applyDelta4"
  - "collapsed4_newDatum"
  - "collapsed4_newInst_unmentioned"
  - "uncollapse_item_only_by_mention"
  - "uncollapse_delta_only_by_mention"
  - "uncollapse_item_only_by_new_mention"
  - "holeAt4_plug"
  - "holeAt4_has_hole"
  - "newInst_mention_separates"
  - "uncollapse_item_iff_new_mention"
  - "one_instance_separates_iff_mentions"
  - "ctx_unary4"
  - "ctx_binary4"
  - "slotOk4_one"
  - "wf_range_clause_needed"
  - "wf_form_clause_needed"
  - "mention_not_sufficient"
  - "delta_mentions_not_sufficient"
  - "iff_needs_distinct_pair"
  - "one_instance_fixture_separates"
  - "recollapse_by_instance"
  - "not_validResponse4_of_collapsed_req"
  - "not_validResponse4_of_collapsed_target"
  - "recollapse_not_validResponse4"
  - "recollapse_breaks_requirement"
  - "collapsed4_unadmitted_pair"
  - "separable4_unadmitted_audit"
  - "collapsedIn4_cons"
  - "family_uncollapse_iff_separates"
  - "family_index_dependence"
  - "family_index_repaired"
  - "collapsedInR4_rename_cons"
  - "genesis_delta_length"
  - "genesis_floor_two_items"
  - "genesis_valid_response_floor"
  - "genesis_two_items_attained"
  - "genesis_floor_needs_no_form"
  - "genesis_floor_needs_no_instance"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_regime4_uncollapse_mutations.rs"
  - "code/rust/tests/spine/distinction.rs"
rust_oracle: "code/rust/math/information_theory/distinction.rs"
test_tiers:
  unit: "code/rust/tests/spine/distinction.rs"
  integration: "code/rust/tests/spine/distinction.rs"
  e2e: "code/rust/tests/spine/distinction.rs"
  mutation: "code/rust/checks/checks_g09/tests/test_regime4_uncollapse_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-124: Regime4 Uncollapse by Mention, Re-collapse Against Requirements, Family Criterion and Genesis Two-Item Floor

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-124` (`L57-REGIME4-UNCOLLAPSE-MENTION-FLOOR`), bucket `DERIVED`, status `LEAN4_AND_PYTHON_VERIFIED`, DAG layer `3_POST_SEAL_SEPARATION_AND_RETENTION`. In `../08_spine/codex_spine.md` it is a derived node of rung 2 (Distinction).

- **Layer of the claim**: formal distinction (the layer named in the DAG statement). No operational specification and no performed witnessing is stated.
- **Source**: Core-only restatement on `MinimalSeparation.Regime4` of `19L57G1@217130a:research/uncollapse/lean/ResearchUncollapse.lean` and `textbook/institutions/units/16_uncollapse_and_recollapse.md`, with new proofs. The module imports `Regime4Renaming` (DER-105), and through it `MinimalSeparation` (DER-06).

### 1.2 Statement as registered in the DAG

The statement field of the node in `dag/derivation_dag.json`, verbatim:

> In fm/lean/WitnessedDifference/Regime4Uncollapse.lean (core-only restatement on MinimalSeparation.Regime4 of 19L57G1@217130a:research/uncollapse/lean/ResearchUncollapse.lean and textbook/institutions/units/16_uncollapse_and_recollapse.md; layer formal distinction): with a local well-formedness predicate Wf4 stated as a hypothesis (instances name declared forms and admitted data), an admitted item that is not an instance mentioning d or d' keeps a collapsed pair collapsed, and so does a whole delta none of whose items is such an instance (uncollapse_item_only_by_mention, uncollapse_delta_only_by_mention); for d distinct from d' a collapsed pair is uncollapsed by one item exactly when the item is an instance new to the regime that mentions d or d' (uncollapse_item_iff_new_mention, newInst_mention_separates), which on a regime with no instances is the Regime4 form of the one-instance touch criterion of PrimitiveContextFloor.one_instance_separates_iff_touches (one_instance_separates_iff_mentions, TFQ-0631); a separated pair is re-collapsed by an instance (recollapse_by_instance), and a delta whose result collapses an imposed requirement or its own target is not a valid response (not_validResponse4_of_collapsed_req, not_validResponse4_of_collapsed_target, recollapse_breaks_requirement); separable4 ranges over bare naturals (separable4_unadmitted_audit, collapsed4_unadmitted_pair, which needs only the range clause of Wf4); for a list of regimes that collapse d, d', adding a regime uncollapses them exactly when it separates them (family_uncollapse_iff_separates), the raw-index family depends on presentation through a Ren4 swap of Regime4Renaming (family_index_dependence), and carrying index maps repairs it (family_index_repaired, collapsedInR4_rename_cons); and every delta from a regime with no forms and no instances that separates any pair has at least two items, attained on R2L4 (genesis_floor_two_items, genesis_valid_response_floor, genesis_two_items_attained). Negative fixtures: each clause of Wf4 (wf_range_clause_needed, wf_form_clause_needed), mention without newness (mention_not_sufficient), the failure of the item criterion at delta level (delta_mentions_not_sufficient), d equal to d' (iff_needs_distinct_pair), and each genesis clause of the floor (genesis_floor_needs_no_form, genesis_floor_needs_no_instance). Minima: task separate any pair from a genesis regime, comparison class every Item4 list on which applyDelta4 succeeds and whose result separates the pair, cost measure item count; DER-07 gives the length-one case on R2L4 and arity-weighted uniqueness, which are not restated. Admissions without a catalog key, named in the module: Wf4, raw natural-number indices, identical-index family comparison and supplied index maps, DecidableEq on Nat, lists and Regime4, chosen fixtures. Differences from the source: restated on Regime4 with new proofs; necessity strengthened to an exact criterion for one item; rule-based fixtures replaced by re-admission because Regime4 has no rules. OPEN/OWED: rule re-collapse, unit 16 recollapse_changes_views and verdict_mono, Apartness packaging, an exact criterion for deltas, any statement outside Wf4.

### 1.3 What is supplied

Admissions named on the node and the owed node that provides each (admissions catalog of the DAG):

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).
- `M2_indexed_context_family`, provided by `OWE-04` (Post-Seal Unfreezing Mechanisms: Multiplicity, Indexed Family, or Dynamics (M1-M3)).
- `S5_additive_cost_target`, provided by `OWE-03` (Symmetry Extension, Composition Law, Retention Axis, and Cost Target Admissions (S2-S5)).

Supplied in the statements themselves, without a catalog key:

- `Wf4`, a local well-formedness predicate stated as a hypothesis: every instance names a declared form (form clause) and only admitted data (range clause). Arities are not demanded.
- Raw natural-number indices for data: `separable4` and `collapsed4` range over bare naturals, admitted or not.
- For families: comparison of regimes at identical indices, and supplied index maps for the repaired version.
- `DecidableEq` on `Nat`, lists and `Regime4`.
- The chosen fixtures (`rangeBad`, `formBad`, `bothMarked`, `unmarked`, `U0both4`, `U0new4`, `markA`, `markB`, `swapRen01`, and `R2L4`, `U0_4` of DER-06).

### 1.4 Definitions

- From DER-06: `Item4` is `newDatum`, `newForm arity` or `newInst form args`; `applyItem4` applies one item and refuses a malformed one; `applyDelta4` applies a list (a delta); `collapsed4 r d d'` says every well-formed context reads `d` and `d'` alike; `separable4` is the existence of a separating context; `validResponse4 r i j δ` says the delta applies, its result separates `i`, `j`, and every requirement of `r` is separated in the result.
- `Wf4 r := (∀ p ∈ r.insts, p.1 < r.forms.length) ∧ (∀ p ∈ r.insts, ∀ x ∈ p.2, x < r.data)`.
- An item *mentions* `d` or `d'` when it is `newInst f args` with `d ∈ args ∨ d' ∈ args`; it is *new* when `(f, args) ∉ r.insts`.
- `collapsedIn4 S d d'`: every regime of the list `S` collapses `d`, `d'` at the same raw indices. `collapsedInR4` carries an index map with each regime.
- A *genesis regime* here is one with `r.forms = []` and `r.insts = []`.

### 1.5 Results

1. **Only a mention can uncollapse.** Under `Wf4 r`, an accepted item that is not an instance mentioning `d` or `d'` keeps a collapsed pair collapsed (`uncollapse_item_only_by_mention`), and so does a whole delta none of whose items is such an instance (`uncollapse_delta_only_by_mention`). Supporting statements: `wf4_applyItem4`, `wf4_applyDelta4`, `collapsed4_newDatum`, `collapsed4_newInst_unmentioned`, `slotsOk_of_derivable`, and the shape lemmas `applyItem4_newDatum_eq`, `applyItem4_newForm_eq`, `applyItem4_newInst_eq`, `applyDelta4_nil`, `applyDelta4_cons`.
2. **Exact criterion for one item.** For `d ≠ d'`, under `Wf4 r`, a collapsed pair is uncollapsed by one accepted item exactly when the item is an instance new to the regime that mentions `d` or `d'` (`uncollapse_item_iff_new_mention`, with `uncollapse_item_only_by_new_mention` and `newInst_mention_separates`; the hole construction is `holeAt4`, `holeAt4_plug`, `holeAt4_has_hole`, `mem_plug4_args`, `hole_reflects4`, `plug4_inj_datum`). On a regime with no instances this is the Regime4 form of the one-instance touch criterion of `PrimitiveContextFloor.one_instance_separates_iff_touches` (TFQ-0631): `separable4 s d d' ↔ d ∈ args ∨ d' ∈ args` (`one_instance_separates_iff_mentions`, `one_instance_fixture_separates`).
3. **Re-collapse.** A separated pair is re-collapsed by an instance: `U0_4` separates (0, 1), and after admitting the instance at datum 1 the pair is collapsed (`recollapse_by_instance`). A delta whose result collapses an imposed requirement, or its own target, is not a valid response (`not_validResponse4_of_collapsed_req`, `not_validResponse4_of_collapsed_target`, `recollapse_not_validResponse4`, `recollapse_breaks_requirement`).
4. **Unadmitted indices.** `separable4` ranges over bare naturals: `U0_4` separates 0 from the unadmitted index 99, and two unadmitted indices are collapsed (`separable4_unadmitted_audit`, `collapsed4_unadmitted_pair`, which needs only the range clause of `Wf4`; `collapsed4_self`).
5. **Families.** For a list of regimes that collapse `d`, `d'`, adding a regime uncollapses them exactly when it separates them (`family_uncollapse_iff_separates`, `collapsedIn4_cons`). The raw-index family depends on presentation: a renaming by the `Ren4` swap of DER-105 turns a collapsed pair into a separated one at the same raw indices (`family_index_dependence`). Carrying index maps repairs it (`family_index_repaired`, `collapsedInR4_rename_cons`).
6. **Genesis floor.** Every delta from a regime with no forms and no instances whose result separates any pair has at least two items (`genesis_floor_two_items`, from `genesis_delta_length`); the same for valid responses (`genesis_valid_response_floor`); two items are attained on `R2L4` by `[newForm 1, newInst 0 [0]]` for the pair (0, 1) (`genesis_two_items_attained`). Shape lemmas for contexts: `ctx_unary4`, `ctx_binary4`, `slotOk4_one`.

### 1.6 Task, comparison class and cost measure

The genesis floor is a lower bound and is stated with its frame, as the DAG statement gives it. **Task**: separate any pair, starting from a genesis regime (no forms and no instances). **Comparison class**: every `Item4` list on which `applyDelta4` succeeds and whose result separates the pair. **Cost measure**: item count (list length). **Bound**: at least 2, attained on `R2L4`. DER-07 gives the length-one case on `R2L4` and arity-weighted uniqueness; they are not restated here. No weights and no uniqueness are claimed by this node.

### 1.7 What is forced and what is admitted

**Forced, given the admissions.** Given `Regime4`, its items and `Wf4`: an uncollapse needs a mentioning instance (item 1), one item uncollapses a distinct collapsed pair exactly when it is a new mentioning instance (item 2), and from a genesis regime two items are needed and suffice on `R2L4` (item 6). Items 3 to 5 hold on their written hypotheses and fixtures.

**Admitted.** `Wf4` as a hypothesis; raw indices; identical-index comparison of a family and the supplied index maps; decidable equality on the carriers; the fixtures. These are the admissions without a catalog key that the module names. The catalog admissions are the indexed context family (OWE-04) and the additive cost target (OWE-03): the floor counts items.

### 1.8 What this node does not show

- **OPEN/OWED**, as the DAG statement lists: rule re-collapse (`Regime4` has no rules; the rule-based fixtures of the source are replaced by re-admission); `recollapse_changes_views` and `verdict_mono` of unit 16; Apartness packaging; an exact criterion for deltas (the one-item criterion fails at delta level, see `delta_mentions_not_sufficient`); any statement outside `Wf4`.
- The floor is a count of items in a declared comparison class. It is not a statement about time, effort or any physical cost, and it says nothing about regimes that already have a form or an instance.
- How a mentioning instance is obtained is not addressed.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.Regime4Uncollapse`, file `fm/lean/WitnessedDifference/Regime4Uncollapse.lean`.
- **Imports**: `Regime4Renaming`. No Mathlib.
- **Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_regime4_uncollapse_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`.
- **Source hash in the receipt**: `d7ac6ed13af7859ad70003998228576097074911882716baf75bcb54c92e8def` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 49 theorems of the module; 49 are bound to this node in the DAG.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module, up to the `:=` that begins each proof.

```lean
theorem uncollapse_item_only_by_mention {r s : Regime4} {it : Item4} {d d' : Nat} (hwf : Wf4 r)
    (hs : applyItem4 r it = some s) (h : collapsed4 r d d')
    (hno : ¬ ∃ f args, it = .newInst f args ∧ (d ∈ args ∨ d' ∈ args)) : collapsed4 s d d'

theorem uncollapse_delta_only_by_mention {d d' : Nat} :
    ∀ (δ : List Item4) {r s : Regime4}, Wf4 r → applyDelta4 r δ = some s → collapsed4 r d d' →
      (∀ it ∈ δ, ¬ ∃ f args, it = .newInst f args ∧ (d ∈ args ∨ d' ∈ args)) →
      collapsed4 s d d'

theorem uncollapse_item_iff_new_mention {r s : Regime4} {it : Item4} {d d' : Nat} (hwf : Wf4 r)
    (hs : applyItem4 r it = some s) (hne : d ≠ d') (h : collapsed4 r d d') :
    ¬ collapsed4 s d d' ↔
      ∃ f args, it = .newInst f args ∧ (f, args) ∉ r.insts ∧ (d ∈ args ∨ d' ∈ args)

theorem one_instance_separates_iff_mentions {r s : Regime4} {f : Nat} {args : List Nat}
    {d d' : Nat} (hi : r.insts = []) (hs : applyItem4 r (.newInst f args) = some s)
    (hne : d ≠ d') : separable4 s d d' ↔ d ∈ args ∨ d' ∈ args

theorem recollapse_by_instance :
    separable4 U0_4 0 1 ∧ applyItem4 U0_4 (.newInst 0 [1]) = some U0both4 ∧
      collapsed4 U0both4 0 1

theorem not_validResponse4_of_collapsed_req {r s : Regime4} {i j : Nat} {δ : List Item4}
    {q : Nat × Nat} (hq : q ∈ r.reqs) (happ : applyDelta4 r δ = some s)
    (hc : collapsed4 s q.1 q.2) : ¬ validResponse4 r i j δ

theorem family_uncollapse_iff_separates (r' : Regime4) (S : List Regime4) {d d' : Nat}
    (hS : collapsedIn4 S d d') : ¬ collapsedIn4 (r' :: S) d d' ↔ separable4 r' d d'

theorem family_index_dependence :
    markB = ⟨3, [1], [(0, [1])], []⟩ ∧ collapsed4 markA 1 2 ∧ separable4 markB 1 2 ∧
      collapsed4 markB (swapRen01.f 1) (swapRen01.f 2) ∧ ¬ collapsedIn4 [markA, markB] 1 2

theorem genesis_floor_two_items {r s : Regime4} {i j : Nat} (δ : List Item4)
    (hf : r.forms = []) (hi : r.insts = []) (happ : applyDelta4 r δ = some s)
    (hsep : separable4 s i j) : 2 ≤ δ.length

theorem genesis_valid_response_floor {r : Regime4} {i j : Nat} (δ : List Item4)
    (hf : r.forms = []) (hi : r.insts = []) (hv : validResponse4 r i j δ) : 2 ≤ δ.length

theorem genesis_two_items_attained :
    R2L4.forms = [] ∧ R2L4.insts = [] ∧ validResponse4 R2L4 0 1 [.newForm 1, .newInst 0 [0]]
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `Quot.sound`, `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem bound to this node depends on `Classical.choice` or `sorryAx`.

- **No axioms** (3): `hole_reflects4`, `plug4_inj_datum`, `holeAt4_plug`
- **`Quot.sound`, `propext`** (37): `mem_plug4_args`, `slotsOk_of_derivable`, `wf4_applyItem4`, `wf4_applyDelta4`, `collapsed4_newDatum`, `collapsed4_newInst_unmentioned`, `uncollapse_item_only_by_mention`, `uncollapse_delta_only_by_mention`, `uncollapse_item_only_by_new_mention`, `holeAt4_has_hole`, `newInst_mention_separates`, `uncollapse_item_iff_new_mention`, `one_instance_separates_iff_mentions`, `ctx_unary4`, `ctx_binary4`, `slotOk4_one`, `wf_range_clause_needed`, `wf_form_clause_needed`, `mention_not_sufficient`, `delta_mentions_not_sufficient`, `iff_needs_distinct_pair`, `one_instance_fixture_separates`, `recollapse_by_instance`, `recollapse_not_validResponse4`, `recollapse_breaks_requirement`, `collapsed4_unadmitted_pair`, `separable4_unadmitted_audit`, `family_uncollapse_iff_separates`, `family_index_dependence`, `family_index_repaired`, `collapsedInR4_rename_cons`, `genesis_delta_length`, `genesis_floor_two_items`, `genesis_valid_response_floor`, `genesis_two_items_attained`, `genesis_floor_needs_no_form`, `genesis_floor_needs_no_instance`
- **`propext`** (9): `collapsed4_self`, `applyDelta4_nil`, `applyDelta4_cons`, `applyItem4_newDatum_eq`, `applyItem4_newForm_eq`, `applyItem4_newInst_eq`, `not_validResponse4_of_collapsed_req`, `not_validResponse4_of_collapsed_target`, `collapsedIn4_cons`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node in the DAG

- `scripts/check_primitive_difference.py`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `tests/test_regime4_uncollapse_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the finite computations, where present, are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node: a search of `code/` for the module name `Regime4Uncollapse` finds nothing. The checks that bear on this node are those of 3.1 and the receipt of §2.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a bound theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `Quot.sound`, `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.8.

### 4.2 Negative controls and countermodels

- Each clause of `Wf4` is needed: `wf_range_clause_needed` and `wf_form_clause_needed` give regimes that violate one clause and in which a non-mentioning item uncollapses a pair.
- Mention without newness is not sufficient (`mention_not_sufficient`); the item criterion fails at delta level (`delta_mentions_not_sufficient`); the criterion needs `d ≠ d'` (`iff_needs_distinct_pair`).
- Each genesis clause of the floor is needed: with a form already present one item suffices (`genesis_floor_needs_no_form`), and with an instance already present one item suffices (`genesis_floor_needs_no_instance`).
- Statement mutations: `tests/test_regime4_uncollapse_mutations.py`; each mutant must fail to compile.

### 4.3 DAG edges

Parents (edges into this node):

- `DER-105` (derives; DERIVED): Regime4 Renaming, Iso4 Symmetry and Transitivity, and Collapse and Separability Transport. Imports Regime4Renaming: Ren4, mapData4, collapsed4_mapData, separable4_iff_not_collapsed4, symmetry of collapse.
- `DER-06` (derives; DERIVED): Pruned 4-Tuple Regime4, Mention Irrelevance, Permutation Invariance, and Kernel Bridge. Uses Regime4, Item4, applyItem4, applyDelta4, collapsed4, separable4 of MinimalSeparation through the import.
- `DER-07` (extends_to; DERIVED): Unary Separator Uniqueness at Cost 2 and Zero-Unary-Weight Three-Item Countermodel (OQ-04 / RT-01). Sits beside cost1_insufficient_general and mu2_unique_general: the genesis floor is for every genesis regime, pair and delta length in item count, without weights or uniqueness.
- `DER-08` (extends_to; DERIVED): Quotient-Refinement Round Bound and Explicit-vs-Derived Accounting Gap (OQ-05 / RT-09). Sits beside the RT-09 re-collapse witness: adds the exact one-item uncollapse criterion and the requirement-refused re-collapse.
- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). Lean 4.33 core is the host logic.
- `OWE-04` (requires_admission; OWED): Post-Seal Unfreezing Mechanisms: Multiplicity, Indexed Family, or Dynamics (M1-M3). The statements work over contexts of Regime4 and over lists of regimes compared by raw or supplied indices.
- `OWE-03` (requires_admission; OWED): Symmetry Extension, Composition Law, Retention Axis, and Cost Target Admissions (S2-S5). The genesis floor is a lower bound on a count of delta items.

Children (edges out of this node):

- None. The node is a leaf of the DAG at the time of writing.
