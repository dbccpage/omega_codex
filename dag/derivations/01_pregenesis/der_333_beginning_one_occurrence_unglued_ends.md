---
id: "DER-333"
code: "WIR-BEGINNING-ONE-OCCURRENCE-UNGLUED-ENDS"
title: "The Beginning as One Occurrence with Unglued Ends: Support, Re-Housing, Initiality in the Class of DER-102, and What Its Bill Leaves Open"
stage: "01_pregenesis"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
uuid: "06d463ec-f98c-5e40-8fd4-4eb356644c10"
spine_rung: "1"
dag_layer: "1_PRE_SEAL_MARK_AND_TORSOR"
parents:
  - "OWE-01"
  - "DER-102"
  - "DER-331"
children: []
ledger_rows:
  - "N03"
  - "N04"
lean_module: "WitnessedDifference.Beginning"
lean_file: "fm/lean/WitnessedDifference/Beginning.lean"
receipt: "dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_beginning_verification.json"
lean_theorems:
  - "related_are_ends"
  - "unoccupied_unrelated"
  - "isEnd_iff_glue"
  - "supported_iff_glue_onto"
  - "ofEnds_injective"
  - "ofEnds_onto_iff_supported"
  - "support_can_fail"
  - "rehouse_rel"
  - "rehouse_outside"
  - "rehouse_irrefl"
  - "merge_makes_loop"
  - "collapse_not_rehousing"
  - "rehouse_supported_iff"
  - "own_ends_glue_id"
  - "own_ends_supported"
  - "own_ends_asymm"
  - "oneOcc_initial"
  - "oneOcc_ne"
  - "oneOcc_edge_iff"
  - "oneOcc_iso_d2"
  - "twoOccA_ne_twoOccB"
  - "twoOcc_not_initial"
  - "not_forced_of_model"
  - "oneOcc_bill"
  - "oneOcc_no_third"
  - "oneOcc_no_second_edge"
  - "third_not_forced"
  - "second_edge_not_forced"
  - "bill_leaves_open"
  - "ne_forced"
  - "beginning_embeds"
  - "step_oneway"
  - "step_carries_beginning"
  - "succ_step_raises"
  - "loop_step_not_oneway"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g06/bin/check_beginning.rs"
  - "code/rust/checks/checks_g06/tests/test_check_beginning.rs"
  - "code/rust/checks/checks_g07/tests/test_beginning_mutations.rs"
  - "code/rust/checks/checks_g03/tests/test_first_50_steps_note.rs"
  - "code/rust/tests/spine/floor.rs"
rust_oracle: "code/rust/math/information_theory/floor.rs"
test_tiers:
  unit: "code/rust/tests/spine/floor.rs"
  integration: "code/rust/tests/spine/floor.rs"
  e2e: "code/rust/tests/spine/floor.rs"
  mutation: "code/rust/checks/checks_g07/tests/test_beginning_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-333: The Beginning as One Occurrence with Unglued Ends: Support, Re-Housing, Initiality in the Class of DER-102, and What Its Bill Leaves Open

- **Statement** Models the initial occurrence as one edge with unglued ends (`own_ends_supported`, `oneOcc_iso_d2`), initial in the `DER-102` pointed-relation class (`oneOcc_initial`). Re-housing into another carrier preserves irreflexivity iff no collapse merges the ends (`rehouse_irrefl`, `collapse_not_rehousing`, `merge_makes_loop`), while two distinct occurrences break initiality (`twoOcc_not_initial`, `twoOccA_ne_twoOccB`). Its explicit bill (`oneOcc_bill`, `bill_leaves_open`) establishes non-equality (`ne_forced`) while leaving a third point (`third_not_forced`) and a second edge (`second_edge_not_forced`) unforced.

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` (`OWE-01`), extending `DER-102` and `DER-331`. Holds on single-occurrence unglued-end structures and finite re-housings into larger carriers.

- **Discharges / Extends** Unifies `DER-102` pointed initiality and `DER-331` unshared-end pointing floor inside `Beginning`, explicitly accounting for the bill (`ne_forced` vs unforced third point and unforced second edge).

- **Counterexamples / Excluded Scope** Gluing or collapsing the two ends creates a self-loop (`merge_makes_loop`); adding a second independent occurrence gives two distinct maps (`twoOccA_ne_twoOccB`), refuting initiality; and `bill_leaves_open` leaves multi-edge dynamics, third elements, and performed occurrence receipts outside its scope.

- **Lean / Rust / Receipt Pointers** [Beginning Lean](../../../fm/lean/Aleph/0.0.2.0.1.OccurrenceSupport.lean) · [Lean receipt](evidence_lean_receipts_wdp_beginning_verification.json) · [Rust primitive check](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs) · [Rust mutation tests](../../../code/rust/checks/checks_g07/tests/test_beginning_mutations.rs) · [Rust spine floor tests](../../../code/rust/tests/spine/floor.rs)

countermodel: Collapsing the two unglued ends creates a loop (`merge_makes_loop`), two occurrences admit two distinct maps (`twoOcc_not_initial`), and the minimal `oneOcc` carrier itself witnesses that neither a third point nor a second edge is forced (`third_not_forced`, `second_edge_not_forced`).

obstructs: Single-occurrence unglued-end initiality cannot extend across end-merging quotients or multi-occurrence models, nor force three-point or multi-step expansion on its own (`bill_leaves_open`).

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-333` (`WIR-BEGINNING-ONE-OCCURRENCE-UNGLUED-ENDS`), bucket `DERIVED`, status `LEAN4_AND_PYTHON_VERIFIED`, DAG layer `1_PRE_SEAL_MARK_AND_TORSOR`. In `../08_spine/codex_spine.md` it is a derived node of rung 1 (Floor).

- **Layer of the claim**: formal distinctions only; none is an operational specification or a performed witnessing. A token is a term of a supplied sort, and that something occurred is not stated. 'Beginning' names the first position in an order of dependence, not a moment.
- **Source**: The statements of `lean4/Handoffs/CosmosBeginning/CosmosBeginningChecks.lean`, the check file of the note `dag/derivations/01_pregenesis/der_333_beginning_record_first_50_steps.md` of 2026-11-11, taken over with their proofs. The definitions `qRel`, `endS`, `endT` and `glue` of DER-331 are imported and not restated, and six controls are added (`support_can_fail`, `collapse_not_rehousing`, `oneOcc_iso_d2`, `bill_leaves_open`, `succ_step_raises`, `loop_step_not_oneway`). The module imports `WitnessedDifference.PointingFloor`. No legacy Lean is reconstructed.

### 1.2 Statement as registered in the DAG

The statement field of the node in `dag/derivation_dag.json`, verbatim:

> In fm/lean/WitnessedDifference/Beginning.lean (the statements of lean4/Handoffs/CosmosBeginning/CosmosBeginningChecks.lean, the check file of the note dag/derivations/01_pregenesis/der_333_beginning_record_first_50_steps.md of 2026-11-11, taken over with their proofs, with the definitions qRel, endS, endT and glue of DER-331 not restated and six controls added; formal distinctions only, none an operational specification or a performed witnessing; a token is a term of a supplied sort, and that something occurred is not stated; 'beginning' names the first position in an order of dependence, not a moment). (1) Support. For a quiver (a sort of occurrences with two end maps into a sort of places), a place that is the end of no occurrence is related to nothing, and related places are ends (unoccupied_unrelated, related_are_ends); a place is an end exactly when the gluing map reaches it (isEnd_iff_glue, supported_iff_glue_onto); the ends modulo 'glued to the same place' map injectively to the places, and onto them exactly when every place is an end (ofEnds_injective, ofEnds_onto_iff_supported); support can fail (support_can_fail). (2) Re-housing. Along an injective map of places the quiver relation between images is the relation between originals, irreflexivity holds of the one exactly when it holds of the other, a place outside the image is no end, and support is kept exactly when the map reaches every place (rehouse_rel, rehouse_irrefl, rehouse_outside, rehouse_supported_iff); a map that sends the two ends of one occurrence to one place makes a loop there, so the injectivity is used (merge_makes_loop, collapse_not_rehousing). (3) The one-occurrence object. With unglued ends the gluing is the identity, every place is an end and no pair is related both ways, for every occurrence sort (own_ends_glue_id, own_ends_supported, own_ends_asymm). The pointed relation oneOcc on Unit x Bool, pointed at the two ends of the one token, has exactly one morphism into every pointed witnessed relation in the class of DER-102 (oneOcc_initial); its points differ and its relation holds from the first to the second and nowhere else (oneOcc_ne, oneOcc_edge_iff); it is isomorphic to d2 of DER-102 by mutually inverse morphisms (oneOcc_iso_d2). With two occurrences there are two distinct morphisms into s2, so uniqueness fails (twoOccA_ne_twoOccB, twoOcc_not_initial). (4) The bill. Forced bill fact is defined as: the fact holds in every model of the bill; one model of the bill in which the fact fails refutes it (not_forced_of_model). With the bill 'the relation of a pointed witnessed relation is irreflexive', oneOcc is a model without a third place and without a second edge (oneOcc_bill, oneOcc_no_third, oneOcc_no_second_edge), so neither is Forced (third_not_forced, second_edge_not_forced); s2 and a three-point object are models that have them, so neither is excluded (bill_leaves_open); the bill does give that the designated points differ and that every morphism from oneOcc into a model is injective (ne_forced, beginning_embeds). (5) A supplied step. If a relation on states strictly raises a Nat count, it has no loop and relates no pair both ways, and the pointed relation on the two states of one step is a model of the bill into which every morphism from oneOcc is injective (step_oneway, step_carries_beginning); the hypothesis is satisfiable and its strictness is used (succ_step_raises, loop_step_not_oneway). Admissions: S0_lean_core_host, including Bool, Unit, Prod, Option, Quot, Nat and Fin; the occurrence sort with one term is here Unit with its term, and the unglued-ends representation Oc x Bool is the chosen definition of DER-331; injectivity of a re-housing map, a step relation and a count that it strictly raises enter as hypotheses. Not claimed: any minimum (no comparison class or cost measure is fixed under which the bill is least; initiality is stated in the class of DER-102 only); a derivation of two-ness (the inequality used is false != true of the host); an occurrence from inside; an operational specification or a performed witnessing; that a step exists or must happen; a ranking of the symmetric pair against the one-way pair (no class of maps other than that of DER-102 is in this node); the statements of item 4 over quivers with the unglued-ends condition.

### 1.3 What is supplied

Admissions named on the node and the owed node that provides each (admissions catalog of the DAG):

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).

Supplied in the statements themselves, without a catalog key:

- Host types `Bool`, `Unit`, `Prod`, `Option`, `Quot`, `Nat` and `Fin`, as part of OWE-01.
- The occurrence sort with one term, here `Unit` with its term, and the unglued-ends representation `Oc × Bool`, the chosen definition of DER-331.
- Injectivity of a re-housing map, as a hypothesis of the re-housing statements.
- A step relation and a `Nat` count that it strictly raises, as hypotheses of item 5.
- The bill of item 4 (`beginningBill`: the relation is irreflexive) and the class of models (pointed witnessed relations of DER-102). Both are declared.

### 1.4 Definitions

- `IsEnd s t v := ∃ o, s o = v ∨ t o = v`; `Supported s t := ∀ v, IsEnd s t v`.
- `GlueKer s t p q := glue s t p = glue s t q` on `Oc × Bool`, and `ofEnds s t : Quot (GlueKer s t) → V` is `glue` descended to the quotient.
- `oneOcc` is the pointed relation on `Unit × Bool` with relation `qRel endS endT`, pointed at `endS ()`, `endT ()`. `twoOcc` is the same on `Bool × Bool`, pointed at the ends of the occurrence `false`.
- `Forced bill fact := ∀ m, bill m → fact m`, for predicates on a type of models.
- `beginningBill P := Irrefl P.r`; `HasThird P := ∃ x, x ≠ P.a ∧ x ≠ P.b`; `HasSecondEdge P := ∃ x y, P.r x y ∧ ¬ (x = P.a ∧ y = P.b)`.
- Fixtures: `collapse : Unit × Bool → Unit`, `succStep` on `Nat`, `loopStep` on `Unit`.

### 1.5 Results

1. **Support.** A place that is the end of no occurrence is related to nothing, and related places are ends (`unoccupied_unrelated`, `related_are_ends`). A place is an end exactly when the gluing map reaches it (`isEnd_iff_glue`, `supported_iff_glue_onto`). The ends modulo "glued to the same place" map injectively to the places, and onto them exactly when every place is an end (`ofEnds_injective`, `ofEnds_onto_iff_supported`). Support can fail (`support_can_fail`: one occurrence from `some false` to `some true` in `Option Bool` leaves `none` unreached).
2. **Re-housing.** Along an injective map `j` of places, the quiver relation between images is the relation between originals (`rehouse_rel`); irreflexivity holds of the one exactly when it holds of the other (`rehouse_irrefl`); a place outside the image is no end (`rehouse_outside`); support is kept exactly when `j` reaches every place (`rehouse_supported_iff`). A map that sends the two ends of one occurrence to one place makes a loop there (`merge_makes_loop`), so the injectivity is used (`collapse_not_rehousing`).
3. **The one-occurrence object.** With unglued ends the gluing is the identity, every place is an end, and no pair is related both ways, for every occurrence sort (`own_ends_glue_id`, `own_ends_supported`, `own_ends_asymm`). `oneOcc` has exactly one morphism into every pointed witnessed relation in the class of DER-102 (`oneOcc_initial`); its points differ and its relation holds from the first to the second and nowhere else (`oneOcc_ne`, `oneOcc_edge_iff`); it is isomorphic to `d2` of DER-102 by mutually inverse morphisms (`oneOcc_iso_d2`). With two occurrences there are two distinct morphisms into `s2`, so uniqueness fails (`twoOccA_ne_twoOccB`, `twoOcc_not_initial`).
4. **The bill.** One model of the bill in which a fact fails refutes that the fact is forced (`not_forced_of_model`). `oneOcc` is a model of `beginningBill` without a third place and without a second edge (`oneOcc_bill`, `oneOcc_no_third`, `oneOcc_no_second_edge`), so neither is forced (`third_not_forced`, `second_edge_not_forced`). `s2` and a three-point object are models that have them, so neither is excluded (`bill_leaves_open`). The bill does give that the designated points differ (`ne_forced`) and that every morphism from `oneOcc` into a model is injective (`beginning_embeds`).
5. **A supplied step.** If a relation on states strictly raises a `Nat` count, it has no loop and relates no pair both ways (`step_oneway`), and the pointed relation on the two states of one step is a model of the bill into which every morphism from `oneOcc` is injective (`step_carries_beginning`). The hypothesis is satisfiable (`succ_step_raises`), and its strictness is used (`loop_step_not_oneway`: a weakly raising relation with a loop).

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** `Forced` has the definition of the module: a fact holds in every model of the bill. Under the bill "the relation of a pointed witnessed relation is irreflexive", forced are: the designated points differ (`ne_forced`), and `oneOcc` maps injectively into every model (`beginning_embeds`). Not forced, and not excluded: a third place and a second edge (`third_not_forced`, `second_edge_not_forced`, `bill_leaves_open`). The support, re-housing and initiality statements hold for every sort and every pair of end maps, given their written hypotheses.

**Admitted.** The host types; the occurrence sort and its one term; the unglued-ends representation; injectivity of a re-housing map; the step relation and its count; the bill and the class of models. Initiality is stated in the class of DER-102 only.

### 1.7 What this node does not show

As listed in the DAG statement, the node does not claim:

- any minimum: no comparison class or cost measure is fixed under which the bill is least, and initiality is stated in the class of DER-102 only;
- a derivation of two-ness (the inequality used is `false ≠ true` of the host);
- an occurrence from inside;
- an operational specification or a performed witnessing;
- that a step exists or must happen (item 5 is conditional on a supplied step);
- a ranking of the symmetric pair against the one-way pair (no class of maps other than that of DER-102 is in this node; see DER-335);
- the statements of item 4 over quivers with the unglued-ends condition.

The note `FIRST_50_STEPS.md` orders 50 steps after the beginning as a reading; only the Lean statements of its sections 1 to 3 are this node. The table of steps and its tags are not DAG content.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.Beginning`, file `fm/lean/WitnessedDifference/Beginning.lean`.
- **Imports**: `WitnessedDifference.PointingFloor`. No Mathlib.
- **Receipt**: `dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_beginning_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`.
- **Source hash in the receipt**: `854148c786068400b3ebbe0301d20fca9d0dfa0216c55d17c2738658b72b1ef1` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 35 theorems of the module; 35 are bound to this node in the DAG.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module, up to the `:=` that begins each proof.

```lean
theorem unoccupied_unrelated {Oc V : Type} (s t : Oc → V) {v : V} (h : ¬ IsEnd s t v) :
    (∀ y, ¬ qRel s t v y) ∧ (∀ x, ¬ qRel s t x v)

theorem ofEnds_injective {Oc V : Type} (s t : Oc → V) :
    ∀ u w : Quot (GlueKer s t), ofEnds s t u = ofEnds s t w → u = w

theorem rehouse_irrefl {Oc V V' : Type} (s t : Oc → V) (j : V → V')
    (hj : ∀ x y, j x = j y → x = y) :
    Irrefl (qRel (fun o => j (s o)) (fun o => j (t o))) ↔ Irrefl (qRel s t)

theorem collapse_not_rehousing :
    Irrefl (qRel (endS (Oc := Unit)) endT) ∧
      ¬ Irrefl (qRel (fun o : Unit => collapse (endS o)) (fun o : Unit => collapse (endT o)))

theorem oneOcc_initial : Initial oneOcc

theorem oneOcc_iso_d2 :
    ∃ (f : Hom oneOcc d2) (g : Hom d2 oneOcc), comp g f = idH oneOcc ∧ comp f g = idH d2

theorem twoOcc_not_initial : ¬ Initial twoOcc

theorem not_forced_of_model {M : Type 1} (bill fact : M → Prop) (m : M) (hm : bill m)
    (hf : ¬ fact m) : ¬ Forced bill fact

theorem third_not_forced : ¬ Forced beginningBill HasThird

theorem second_edge_not_forced : ¬ Forced beginningBill HasSecondEdge

theorem bill_leaves_open :
    (∃ P, beginningBill P ∧ HasSecondEdge P) ∧ (∃ P, beginningBill P ∧ HasThird P)

theorem ne_forced : Forced beginningBill (fun P => P.a ≠ P.b)

theorem beginning_embeds (T : PtdRel) (hT : beginningBill T) (h : Hom oneOcc T) :
    ∀ x y : oneOcc.X, h.f x = h.f y → x = y

theorem step_carries_beginning {S : Type} (step : S → S → Prop) (mu : S → Nat)
    (hmu : ∀ x y, step x y → mu x < mu y) (s s' : S) (h : step s s') :
    beginningBill ⟨S, step, s, s', h⟩ ∧
      ∀ k : Hom oneOcc ⟨S, step, s, s', h⟩, ∀ x y, k.f x = k.f y → x = y
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `Quot.sound`, `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem bound to this node depends on `Classical.choice` or `sorryAx`.

- **No axioms** (27): `related_are_ends`, `unoccupied_unrelated`, `isEnd_iff_glue`, `supported_iff_glue_onto`, `ofEnds_onto_iff_supported`, `support_can_fail`, `rehouse_rel`, `rehouse_outside`, `rehouse_irrefl`, `merge_makes_loop`, `collapse_not_rehousing`, `rehouse_supported_iff`, `own_ends_glue_id`, `own_ends_supported`, `own_ends_asymm`, `twoOccA_ne_twoOccB`, `twoOcc_not_initial`, `not_forced_of_model`, `oneOcc_bill`, `oneOcc_no_third`, `third_not_forced`, `ne_forced`, `beginning_embeds`, `step_oneway`, `step_carries_beginning`, `succ_step_raises`, `loop_step_not_oneway`
- **`Quot.sound`** (7): `ofEnds_injective`, `oneOcc_initial`, `oneOcc_ne`, `oneOcc_edge_iff`, `oneOcc_iso_d2`, `oneOcc_no_second_edge`, `second_edge_not_forced`
- **`Quot.sound`, `propext`** (1): `bill_leaves_open`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node in the DAG

- `scripts/check_primitive_difference.py`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `scripts/check_beginning.py`: finite computation, standard library only, independent of the Lean module (see §4.2).
- `tests/test_check_beginning.py`: unit tests of the finite-computation script of the same name.
- `tests/test_beginning_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`.
- `tests/test_first_50_steps_note.py`: binds the research note `dag/derivations/01_pregenesis/der_333_beginning_record_first_50_steps.md` to the repository (DAG ids, Lean names, receipt numbers).

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the finite computations, where present, are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node: a search of `code/` for the module name `Beginning` finds nothing. The checks that bear on this node are those of 3.1 and the receipt of §2.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a bound theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `Quot.sound`, `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- The six added controls: `support_can_fail` (support is a condition, not automatic), `collapse_not_rehousing` (injectivity is used), `oneOcc_iso_d2` (the object is `d2` in another housing, so nothing beyond DER-102 is claimed by its initiality), `bill_leaves_open` (not forced does not mean excluded), `succ_step_raises` (the step hypothesis is satisfiable), `loop_step_not_oneway` (strictness is used).
- `twoOcc_not_initial` is the control on the number of occurrences.
- Finite computation independent of Lean: `scripts/check_beginning.py` enumerates quivers, maps and pointed relations on 1 to 3 places (tested by `tests/test_check_beginning.py`).
- `tests/test_first_50_steps_note.py` binds the research note to the repository (DAG ids, Lean names, and the numbers quoted from this node's receipt).
- Statement mutations: `tests/test_beginning_mutations.py`; each mutant must fail to compile.

### 4.3 DAG edges

Parents (edges into this node):

- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). Lean 4.33 core is the host logic (S0_lean_core_host); the two distinct constructors of Bool are the two unglued ends, and Unit, Prod, Option, Quot, Nat and Fin are used as host types.
- `DER-102` (derives; DERIVED): Pointed Initiality: Unique Maps from the Oriented Two-Point Witness. uses, through the import of PointingFloor, PtdRel, Hom, Initial, comp, idH, d2, s2 and wideObj of PointedInitiality and its statements d2_initial, initial_unique, initial_a_ne_b, initial_edge_iff and wideObj_irrefl: the one-occurrence object is stated to be initial in that class and isomorphic to d2
- `DER-331` (derives; DERIVED): The Pointing Floor: the Least Relation on a Supplied Pair, Two Independence Pairs, and Reading A from One Occurrence Token with Unshared Ends. imports PointingFloor and uses qRel, endS, endT, glue, quiver_token, quiver_irrefl_iff and own_ends_noloop: support, re-housing and the one-occurrence object are stated for the quiver relation and the unglued-ends representation defined there

Children (edges out of this node):

- None. The node is a leaf of the DAG at the time of writing.
