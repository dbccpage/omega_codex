# The beginning as one occurrence with unglued ends

Module: `fm/lean/WitnessedDifference/Beginning.lean`, DAG node DER-333.
Receipt: `dag/derivations/01_pregenesis/evidence/lean_receipts/wdp_beginning_verification.json` (35 theorems; 27 use no axiom, 7 use
`Quot.sound` only, 1 uses `propext` and `Quot.sound`). `Quot.sound` is used by the quotient
of ends by gluing (`ofEnds_injective`), by function extensionality in the uniqueness half of
`oneOcc_initial`, and by the statements of DER-102 that later ones call (`d2_initial`,
`initial_a_ne_b`, `initial_edge_iff`). `propext` appears in one statement,
`bill_leaves_open`, which calls `wideObj_irrefl` of DER-102, itself `propext` and
`Quot.sound` in its own receipt. The checker's allowed set for this module is `propext` and
`Quot.sound`, so a use of `Classical.choice` fails the receipt.
Mutations: `code/rust/checks/checks_g07/tests/test_beginning_mutations.rs` (45 statement mutants that must fail to
compile; every one of the 35 statements has at least one, each mutated statement is also
refuted inside the mutant by a named counterexample, and a witness that uses a placeholder
is rejected).
Finite check: `code/rust/checks/checks_g06/src/bin/check_beginning.rs`, label FINITE_COMPUTATION, with
`code/rust/checks/checks_g06/tests/test_check_beginning.rs`. It enumerates quivers, maps of places, pointed relations
and counts on small carriers in Rust, independently of Lean.

Source: `lean4/Handoffs/CosmosBeginning/CosmosBeginningChecks.lean`, the check file of the note
`dag/derivations/01_pregenesis/der_333/beginning_record/FIRST_50_STEPS.md` (2026-11-11). The slice was proposed in
`dag/derivations/01_pregenesis/der_333/beginning_record/SLICE_PROPOSAL.md` and agreed as proposed on 2026-11-11. No
legacy Lean is reconstructed in this node.

## What the node says

Layer: formal distinction throughout. A token below is a term of a supplied sort. That
something occurred, was recorded or was witnessed is not stated. "Beginning" names the first
position in an order of dependence, not a moment.

1. **Support: no place apart from the ends.** A quiver is a sort of occurrences with two end
   maps into a sort of places. A place where no occurrence starts or stops is related to
   nothing, and the relation holds between ends only. The ends of all occurrences, taken
   modulo "land on the same place", map injectively to the places, and onto them exactly
   when every place is an end. Support can fail: one occurrence into three places leaves
   one place unoccupied.
2. **Re-housing: the places can be moved without changing a fact.** Moving the places along
   an injective map changes no relational fact, keeps irreflexivity both ways, adds
   unoccupied places only, and keeps support exactly when the map reaches every place. A
   map that merges the two ends of one occurrence makes a loop, so the injectivity is used.
3. **The one-occurrence object.** One occurrence with its two ends unglued, pointed at
   them, has exactly one morphism into every pointed witnessed relation, in the class of
   DER-102 (point-preserving and edge-preserving maps). It is isomorphic to `d2` of
   DER-102: the same object in another housing of its two places. Its two points differ,
   its relation holds from the one end to the other and nowhere else, every place of it is
   an end, and no pair is related both ways. With two occurrences uniqueness fails.
4. **The bill and what it forces.** `Forced bill fact` is defined as "the fact holds in
   every model of the bill". The bill read here is irreflexivity of a pointed witnessed
   relation. It forces that the two designated points differ and that every morphism from
   the one-occurrence object is injective. It forces neither a third place nor a second
   edge, and it excludes neither: the one-occurrence object has neither, the symmetric pair
   has a second edge, and a three-point object has a third place, all three being models.
5. **A step, if one is supplied.** A relation that strictly raises a `Nat` count has no loop
   and relates no pair both ways, and the pointed relation on the two states of one step is
   a model of the bill into which the one-occurrence object maps injectively. The
   hypothesis is satisfiable ("add one" on `Nat`), and its strictness is used (a looping
   step does not lower a constant count and has a loop).

In one sentence: given the host, one token and the unglued-ends representation, the
one-occurrence object is the initial pointed witnessed relation of DER-102 in another
housing; nothing in its bill selects a next step either way, and any supplied step that
strictly raises a count is again a one-way pair with no loop.

## Supplied, not derived

- The host: Lean 4.33 core, with `Bool`, `Unit`, `Prod`, `Option`, `Quot`, `Nat` and `Fin`
  (OWE-01).
- An occurrence sort with one term: here `Unit` and `()`. This is the supply that OWE-02
  names, in occurrence-first form; the node has no edge from OWE-02, as DER-331 has none,
  because no theorem takes that supply as a term.
- The unglued-ends representation `Oc × Bool` of DER-331, a chosen definition.
- Injectivity of a re-housing map, as a hypothesis where it is used.
- In item 5: a step relation and a count that it strictly raises, as hypotheses.

## Not claimed

- No minimum. The bill (host, one token, ends not glued) is a sufficient supply for the
  statements below. No task, comparison class and cost measure are fixed under which it is
  least, so it is not called minimal. Initiality is stated in one named class: pointed
  witnessed relations with the morphisms of DER-102.
- Two-ness is not derived. The inequality used is `false ≠ true` of the host.
- No occurrence from inside. The token is supplied; nothing here produces one.
- No operational specification and no performed witnessing.
- That a step exists, or must happen, is not stated. Item 5 is conditional on a supplied
  step relation. `third_not_forced` and `second_edge_not_forced` say that the bill does not
  select one; `bill_leaves_open` says that it does not exclude one.
- `Forced` is the predicate defined in this module and no more. Its models here are the
  pointed witnessed relations of DER-102; the same statements over quivers with the
  unglued-ends condition are not carried.
- The symmetric pair is not ranked against the one-way pair. Initiality here is relative
  to edge-preserving maps; no other class of maps is in this node, and no edge from OWE-03
  is drawn.
- The host is not removed and not priced.

## Statements

| Theorem | Statement | Axioms |
|---|---|---|
| `related_are_ends` | `qRel s t x y → IsEnd s t x ∧ IsEnd s t y` | none |
| `unoccupied_unrelated` | `¬ IsEnd s t v → (∀ y, ¬ qRel s t v y) ∧ (∀ x, ¬ qRel s t x v)` | none |
| `isEnd_iff_glue` | `IsEnd s t v ↔ ∃ p, glue s t p = v` | none |
| `supported_iff_glue_onto` | `Supported s t ↔ ∀ v, ∃ p, glue s t p = v` | none |
| `ofEnds_injective` | `∀ u w : Quot (GlueKer s t), ofEnds s t u = ofEnds s t w → u = w` | Quot.sound |
| `ofEnds_onto_iff_supported` | `(∀ v, ∃ u, ofEnds s t u = v) ↔ Supported s t` | none |
| `support_can_fail` | `¬ Supported (fun _ : Unit => some false) (fun _ : Unit => some true)` | none |
| `rehouse_rel` | for injective `j`: `qRel (j ∘ s) (j ∘ t) (j x) (j y) ↔ qRel s t x y` | none |
| `rehouse_outside` | `(∀ x, j x ≠ v') → ¬ IsEnd (j ∘ s) (j ∘ t) v'` | none |
| `rehouse_irrefl` | for injective `j`: `Irrefl (qRel (j ∘ s) (j ∘ t)) ↔ Irrefl (qRel s t)` | none |
| `merge_makes_loop` | `j (s o) = j (t o) → qRel (j ∘ s) (j ∘ t) (j (s o)) (j (s o))` | none |
| `collapse_not_rehousing` | `Irrefl (qRel endS endT)` on `Unit × Bool`, and `¬ Irrefl` of its image under `collapse` | none |
| `rehouse_supported_iff` | for injective `j`: `Supported (j ∘ s) (j ∘ t) ↔ Supported s t ∧ ∀ v', ∃ x, j x = v'` | none |
| `own_ends_glue_id` | `glue endS endT p = p` | none |
| `own_ends_supported` | `Supported endS endT`, for every occurrence sort | none |
| `own_ends_asymm` | `∀ x y, qRel endS endT x y → ¬ qRel endS endT y x`, for every occurrence sort | none |
| `oneOcc_initial` | `Initial oneOcc` | Quot.sound |
| `oneOcc_ne` | `oneOcc.a ≠ oneOcc.b` | Quot.sound |
| `oneOcc_edge_iff` | `oneOcc.r x y ↔ x = oneOcc.a ∧ y = oneOcc.b` | Quot.sound |
| `oneOcc_iso_d2` | `∃ (f : Hom oneOcc d2) (g : Hom d2 oneOcc), comp g f = idH oneOcc ∧ comp f g = idH d2` | Quot.sound |
| `twoOccA_ne_twoOccB` | `twoOccA ≠ twoOccB`, two morphisms from `twoOcc` to `s2` | none |
| `twoOcc_not_initial` | `¬ Initial twoOcc` | none |
| `not_forced_of_model` | `bill m → ¬ fact m → ¬ Forced bill fact` | none |
| `oneOcc_bill` | `beginningBill oneOcc` | none |
| `oneOcc_no_third` | `¬ HasThird oneOcc` | none |
| `oneOcc_no_second_edge` | `¬ HasSecondEdge oneOcc` | Quot.sound |
| `third_not_forced` | `¬ Forced beginningBill HasThird` | none |
| `second_edge_not_forced` | `¬ Forced beginningBill HasSecondEdge` | Quot.sound |
| `bill_leaves_open` | `(∃ P, beginningBill P ∧ HasSecondEdge P) ∧ (∃ P, beginningBill P ∧ HasThird P)` | propext, Quot.sound |
| `ne_forced` | `Forced beginningBill (fun P => P.a ≠ P.b)` | none |
| `beginning_embeds` | `beginningBill T → ∀ h : Hom oneOcc T, ∀ x y, h.f x = h.f y → x = y` | none |
| `step_oneway` | `(∀ x y, step x y → mu x < mu y) → (∀ x, ¬ step x x) ∧ (∀ x y, step x y → ¬ step y x)` | none |
| `step_carries_beginning` | same hypothesis and `h : step s s'`: `beginningBill ⟨S, step, s, s', h⟩` and every `k : Hom oneOcc ⟨S, step, s, s', h⟩` is injective | none |
| `succ_step_raises` | `∀ x y : Nat, succStep x y → x < y` | none |
| `loop_step_not_oneway` | `(∀ x y : Unit, loopStep x y → mu x ≤ mu y) ∧ ¬ (∀ x : Unit, ¬ loopStep x x)`, with `mu` the constant count `fun _ => 0` | none |

In the table `j ∘ s` abbreviates `fun o => j (s o)`, which is how the module writes it, and
"injective `j`" abbreviates the hypothesis `∀ x y, j x = j y → x = y`. The definitions are
`IsEnd s t v := ∃ o, s o = v ∨ t o = v`, `Supported s t := ∀ v, IsEnd s t v`,
`GlueKer s t p q := glue s t p = glue s t q`, `ofEnds s t := Quot.lift (glue s t) _`,
`oneOcc := ⟨Unit × Bool, qRel endS endT, endS (), endT (), _⟩`,
`twoOcc := ⟨Bool × Bool, qRel endS endT, endS false, endT false, _⟩`,
`Forced bill fact := ∀ m, bill m → fact m`, `beginningBill P := Irrefl P.r`,
`HasThird P := ∃ x, x ≠ P.a ∧ x ≠ P.b` and
`HasSecondEdge P := ∃ x y, P.r x y ∧ ¬ (x = P.a ∧ y = P.b)`.
The axiom column is the checker's output in the receipt, not a reading of the proofs.

## Against the source file

Taken over with proofs from the check file: support, re-housing, the one-occurrence object,
the forcing definition with its two refusals, and the two step statements. Not restated:
`qRel`, `endS`, `endT` and `glue`, which are those of DER-331. Not carried:
`ownEnds_irrefl`, which is `quiver_irrefl_iff` with `own_ends_noloop` of DER-331. Carried
under another name and for every occurrence sort: `ownEnds_oneway`, as `own_ends_asymm`.
Renamed to the spelling of DER-331: `ownEnds_glue_id` and `ownEnds_supported`. Added and not
in the check file, each a control on a hypothesis or on a one-sided statement:
`support_can_fail`, `collapse_not_rehousing`, `oneOcc_iso_d2`, `bill_leaves_open`,
`succ_step_raises`, `loop_step_not_oneway`.

## Prior work this stands on

- DER-331 (PointingFloor): `qRel`, `endS`, `endT`, `glue`, `quiver_token`,
  `quiver_irrefl_iff`, `own_ends_noloop`. DER-331 shows that one token with unshared ends
  has reading A and the one-way property; this node adds support, re-housing, initiality
  and the bill.
- DER-102 (PointedInitiality): `PtdRel`, `Hom`, `Initial`, `comp`, `idH`, `d2`, `s2`,
  `wideObj`, `d2_initial`, `initial_unique`, `initial_a_ne_b`, `initial_edge_iff`,
  `wideObj_irrefl`. `oneOcc_iso_d2` says the object of this node is the object of DER-102.
- DER-18 (`strict_measure_irrefl`, `strict_measure_asymm`, `strict_measure_no_return`) is
  the registered no-return law for a strictly increasing measure. `step_oneway` restates
  its content for a bare `Nat` count so that `step_carries_beginning` can be stated; no
  edge from DER-18 is drawn because nothing of DER-18 is imported.
- The note `dag/derivations/01_pregenesis/der_333/beginning_record/FIRST_50_STEPS.md` orders 50 steps after this node
  and cites existing nodes for them. That order is the note's reading and adds no DAG edge.
