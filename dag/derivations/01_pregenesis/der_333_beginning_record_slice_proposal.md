# Slice proposal: register the beginning

Date: 2026-11-11. Status: proposal only. Nothing is built in the repository and no id is
reserved. Under AGENTS.md this waits for your agreement.

It follows your choice of 2026-11-11 23:15 UTC: the one-way pair first, the both-ways pair
admitted at step 15 as the DAG orders it.

## The slice in five lines

One Lean module placed after the pointing floor, one DAG node, one doc page, and the
50-step note with a test.

| Part | Says | Example statement |
|---|---|---|
| A. Support | Places are the glued ends, when every place is an end | `ofEnds_onto_iff_supported` |
| B. Re-housing | An injective change of places changes no relational fact; merging two ends makes a loop | `rehouse_rel`, `collapse_not_rehousing` |
| C. The object | One occurrence with unglued ends has exactly one map into every pointed relation; two occurrences do not | `oneOcc_initial`, `twoOcc_not_initial` |
| D. The bill | What holds in every model of the bill, and what the bill leaves open both ways | `ne_forced`, `third_not_forced`, `bill_leaves_open` |
| E. A step | A step that strictly raises a count is one-way and carries an injective copy of the beginning | `step_carries_beginning` |

## 1. Source

- Mine, 2026-11-11, Library folder `cosmos_beginning/`: `CosmosBeginningChecks.lean`
  (30 statements, compiled on main 7e3b452) and `FIRST_50_STEPS.md`.
- The module as proposed: `cosmos_beginning/slice/Beginning.lean`. It compiles with
  `lake env lean` against the head of draft PR #60 (1c724aa). 35 statements: 27 use no
  axiom, 7 use `Quot.sound`, 1 uses `propext` and `Quot.sound`. Report:
  `cosmos_beginning/slice/Beginning.axioms.txt`.
- Changes from the check file:
  - `qRel`, `endS`, `endT`, `glue` are imported from PointingFloor (DER-331), not restated.
  - `ownEnds_irrefl` is dropped. It is the floor's `quiver_irrefl_iff` with
    `own_ends_noloop`.
  - `ownEnds_oneway` stays as `own_ends_asymm`. It covers every pair and needs no token;
    the floor's `own_ends_a_o` covers the designated pair of one token.
  - Six controls are added: `support_can_fail`, `collapse_not_rehousing`, `oneOcc_iso_d2`,
    `bill_leaves_open`, `succ_step_raises`, `loop_step_not_oneway`.
- No legacy Lean is reconstructed. Genesis (19L57G1) and the audit of 2026-11-05 are cited
  in the note only.

What is already in the repository and is not claimed as new: initiality of the oriented
two-point object (DER-102) and reading A from one token (DER-331). `oneOcc_iso_d2` says the
one-occurrence object is that same object in another housing. New here: the support rule,
the re-housing rule, the two-sided statements about the bill, and the step statement.

## 2. Assumptions

Supplied, not derived.

| Supplied | Form in the module |
|---|---|
| The host: Lean 4.33 core with `Bool`, `Unit`, `Prod`, `Quot`, `Nat` (OWE-01) | ambient |
| One token: an occurrence sort with one term | `Unit` and `()`, a fixture |
| Ends not glued | the representation `Oc × Bool`, a chosen definition; the inequality is the host's `false ≠ true` |
| A re-housing map is injective | hypothesis `hj`; control `collapse_not_rehousing` |
| A step relation and a `Nat` count it strictly raises | hypothesis `hmu`; satisfiable by `succ_step_raises`; control `loop_step_not_oneway`. In the note this is admission M3, not a derived fact |
| The bill, for part D | `beginningBill P := Irrefl P.r`. The models are all pointed relations of DER-102 with an irreflexive relation |

Definition used for the word: `Forced bill fact := ∀ m, bill m → fact m`.

## 3. Intended result

### Lean module `fm/lean/WitnessedDifference/Beginning.lean`

```lean
-- A. Support
theorem unoccupied_unrelated (h : ¬ IsEnd s t v) : (∀ y, ¬ qRel s t v y) ∧ (∀ x, ¬ qRel s t x v)
theorem ofEnds_injective : ∀ u w : Quot (GlueKer s t), ofEnds s t u = ofEnds s t w → u = w
theorem ofEnds_onto_iff_supported : (∀ v, ∃ u, ofEnds s t u = v) ↔ Supported s t
-- B. Re-housing
theorem rehouse_rel (hj : ∀ x y, j x = j y → x = y) (x y : V) :
    qRel (fun o => j (s o)) (fun o => j (t o)) (j x) (j y) ↔ qRel s t x y
theorem merge_makes_loop (h : j (s o) = j (t o)) :
    qRel (fun o => j (s o)) (fun o => j (t o)) (j (s o)) (j (s o))
-- C. The object
theorem oneOcc_initial : Initial oneOcc
theorem oneOcc_iso_d2 :
    ∃ (f : Hom oneOcc d2) (g : Hom d2 oneOcc), comp g f = idH oneOcc ∧ comp f g = idH d2
theorem twoOcc_not_initial : ¬ Initial twoOcc
-- D. The bill
theorem ne_forced : Forced beginningBill (fun P => P.a ≠ P.b)
theorem third_not_forced : ¬ Forced beginningBill HasThird
theorem second_edge_not_forced : ¬ Forced beginningBill HasSecondEdge
theorem bill_leaves_open :
    (∃ P, beginningBill P ∧ HasSecondEdge P) ∧ (∃ P, beginningBill P ∧ HasThird P)
theorem beginning_embeds (T : PtdRel) (hT : beginningBill T) (h : Hom oneOcc T) :
    ∀ x y : oneOcc.X, h.f x = h.f y → x = y
-- E. A step
theorem step_oneway (hmu : ∀ x y, step x y → mu x < mu y) :
    (∀ x, ¬ step x x) ∧ (∀ x y, step x y → ¬ step y x)
theorem step_carries_beginning (hmu : ∀ x y, step x y → mu x < mu y) (s s' : S) (h : step s s') :
    beginningBill ⟨S, step, s, s', h⟩ ∧
      ∀ k : Hom oneOcc ⟨S, step, s, s', h⟩, ∀ x y, k.f x = k.f y → x = y
```

Binders for the sorts and maps are left out above. The full list of 35, with complete
statements and proofs, is in the draft file.

### DAG node

| Field | Value |
|---|---|
| id | the next unused DER id when built. DER-331 is PR #60 and DER-332 is the S9.2 slice, so DER-333 unless taken |
| code | `WIR-BEGINNING-ONE-OCCURRENCE-UNGLUED-ENDS` |
| bucket, layer | DERIVED, `1_PRE_SEAL_MARK_AND_TORSOR` (the layer of DER-102 and DER-331) |
| edges in | OWE-01 `requires_admission`; DER-102 `derives`; DER-331 `derives` |
| edges not added | OWE-02, by your rule on PR #60. OWE-03, because the symmetric closure is not used; it is the next admission (step 15) |
| admissions listed | `S0_lean_core_host`. `defines_admissions` empty. No catalog change |

### Prose

- `../06_wdp/notes/wdp_beginning.md`, in the shape of `../06_wdp/notes/wdp_pointing_floor.md`: what the node says,
  what is supplied, what is not claimed.
- `der_333_beginning_record_first_50_steps.md` with the check file, as a research note. Its
  Lean names are updated to the registered module. It adds no edges between existing nodes:
  the order of the 50 steps is the order of the telling. Steps 1 to 13 are the one-way pair,
  step 14 is the tie, step 15 admits the both-ways pair (S2, OWE-03).

### Not claimed, written into the node and the doc

- No minimum. The bill (host, one token, ends not glued) is a sufficient supply for these
  statements; no comparison class or cost measure is fixed under which it is least.
- No derived two-ness. The two is the host's `Bool`.
- No endogenous occurrence. A token is a term of a supplied sort.
- No operational specification and no performed witnessing. Layer: formal distinction.
- No statement that a step exists or must happen. Part E is conditional on a supplied step.
- The host is not removed and not priced. OWE-02 keeps its text.

## 4. Checks

1. `lake build WitnessedDifference.Beginning`; receipt `evidence_lean_receipts_wdp_beginning_verification.json`
   with per-statement axioms and the import closure. Allowed set: `propext`, `Quot.sound`,
   each statement pinned to what it uses now.
2. `tests/test_beginning_mutations.py`: for every statement at least one mutant that must
   fail to compile, with a named counterexample inside the mutant as in PR #60. Examples:
   drop `hj` from `rehouse_rel`; put `twoOcc` for `oneOcc` in `oneOcc_initial`; put `≤` for
   `<` in `step_oneway`; drop the negation in `third_not_forced`.
3. `scripts/check_beginning.py`, label FINITE_COMPUTATION, independent of Lean, with
   `tests/test_check_beginning.py`. On carriers of size at most 3 it enumerates quivers,
   maps and pointed relations and checks: an unoccupied place is unrelated; every injective
   map keeps the relation and irreflexivity; every map that merges the ends of one
   occurrence makes a loop; the one-occurrence object has exactly one map into each pointed
   relation and the two-occurrence object has two into `s2`; every irreflexive pointed
   relation has `a ≠ b`, some have a third place and some do not; every step relation with
   a strictly raised count is irreflexive and asymmetric.
4. `tests/test_first_50_steps_note.py`: rows numbered 1 to 50; counts 12 ADMIT, 33 FORCED,
   3 TIE, 2 PRICED; every backticked Lean name is a declaration in the repository; every
   DAG id exists; the barred words are absent.
5. The repository's gates: `scripts/validate_derivation_dag.py --run-checks`, the two
   generators in their order, the count literals and README strings updated by key,
   `tests/test_dag_scope_counts.py`, and the full `unittest discover -s tests`.
6. Evidence class: local receipts. Hosted CI has not started a run since 2026-11-10.

## 5. Unresolved questions

Each has the default I will take unless you say otherwise.

1. **Name.** Default `Beginning` for the module and the doc, with "beginning" defined as the
   first position in an order of dependence, not a moment. A neutral alternative is
   `OccurrenceSupport`.
2. **Where the 50-step note lives.** Default `research/cosmos_beginning/`, as a note with a
   test, not a `docs/` page and not DAG edges. The tags in it (ADMIT, FORCED, TIE, PRICED)
   are the note's reading, not DAG statuses.
3. **Three admissions in the note with no catalog tag** (register and readout, the event,
   demand). Default: not in this slice. A catalog change is its own slice.
4. **Token and unglued ends in the catalog.** Default: no entry. They stay a parameter and
   a chosen definition, as in DER-331.
5. **The models of the bill.** Default: pointed relations, the class of DER-102, with
   irreflexivity as the bill. An alternative is to quantify over quivers with the
   unglued-ends condition; I have not checked that the same statements hold there.
6. **Order of landing.** The module imports PointingFloor, so PR #60 must be on main first.
   DER-332 is in work on top of #60. Default: on your agreement I build on the head of #60
   and verify locally, then open the draft PR to main once #60 is merged, registering the
   counts on the main of that moment. Whichever of DER-332 and this slice lands second
   regenerates the audits.
7. **Still open in the mathematics, and not settled by this slice:** whether the pointing
   can be produced as data, a formulation of irreflexivity without a readout, and a source
   of demand from inside (OWE-07, OWE-13).
