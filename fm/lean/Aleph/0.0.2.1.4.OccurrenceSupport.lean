import WitnessedDifference.PointingFloor

/-!
AuthorityEffect: None.

# The beginning as one occurrence with unglued ends

AuthorityEffect: None.

External root note: `WitnessedDifference.PointingFloor` lives at
`fm/lean/Math/WitnessedDifference/PointingFloor.lean` (registered in
`fm/lean/lakefile.toml`, outside the `fm/lean/Aleph` address manifest).

Source: `research/cosmos_beginning/CosmosBeginningChecks.lean`, the check file of the note
`research/cosmos_beginning/FIRST_50_STEPS.md` (2026-11-11). Its statements are taken over
with their proofs, with these changes: the definitions `qRel`, `endS`, `endT` and `glue` are
those of PointingFloor (DER-331) and are not restated; `ownEnds_irrefl` is not carried,
because it is `quiver_irrefl_iff` with `own_ends_noloop` of PointingFloor; `ownEnds_oneway`
is carried as `own_ends_asymm`; six controls are added (`support_can_fail`,
`collapse_not_rehousing`, `oneOcc_iso_d2`, `bill_leaves_open`, `succ_step_raises`,
`loop_step_not_oneway`). No legacy Lean is reconstructed here. Prior work this module leans
on and does not restate: `PtdRel`, `Hom`, `Initial`, `d2`, `s2`, `wideObj`, `d2_initial`,
`initial_unique`, `initial_a_ne_b`, `initial_edge_iff` of PointedInitiality (DER-102).

Layer: formal distinction throughout. A token `o : Oc` is a term of a supplied sort; that
something occurred is not stated. Nothing here is an operational specification or a
performed witnessing. "Beginning" names the first position in an order of dependence, not a
moment.

Content.
* Support. A quiver is a sort of occurrences with two end maps into a sort of places. A
  place is an end when some occurrence starts or stops there. A place that is no end is
  related to nothing (`unoccupied_unrelated`), and the relation holds between ends only
  (`related_are_ends`). The ends of all occurrences modulo "land on the same place" map
  injectively to the places (`ofEnds_injective`), and onto them exactly when every place is
  an end (`ofEnds_onto_iff_supported`). Support can fail (`support_can_fail`).
* Re-housing. Moving the places along an injective map changes no relational fact
  (`rehouse_rel`, `rehouse_irrefl`), adds unoccupied places only (`rehouse_outside`), and
  keeps support exactly when the map reaches every place (`rehouse_supported_iff`). A map
  that merges the two ends of one occurrence makes a loop (`merge_makes_loop`), so the
  injectivity is used (`collapse_not_rehousing`).
* The one-occurrence object. One occurrence with its two ends unglued, pointed at them, has
  exactly one morphism into every pointed witnessed relation (`oneOcc_initial`). It is
  isomorphic to `d2` of PointedInitiality (`oneOcc_iso_d2`): the same object in another
  housing. With two occurrences uniqueness fails (`twoOcc_not_initial`).
* The bill. `Forced bill fact` is "the fact holds in every model of the bill". The bill
  read here is irreflexivity of a pointed witnessed relation (`beginningBill`). It forces
  that the two designated points differ (`ne_forced`) and that every morphism from the
  one-occurrence object is injective (`beginning_embeds`). It forces neither a third place
  nor a second edge (`third_not_forced`, `second_edge_not_forced`), and it excludes neither
  (`bill_leaves_open`).
* A step. A relation that strictly raises a `Nat` count has no loop and relates no pair
  both ways (`step_oneway`), and the pointed relation on the two states of one step is a
  model of the bill (`step_carries_beginning`). The hypothesis is satisfiable
  (`succ_step_raises`) and its strictness is used (`loop_step_not_oneway`).

Supplied, not derived: the host (Lean core, with `Bool`, `Unit`, `Prod`, `Option`, `Quot`,
`Nat`, `Fin`); an occurrence sort with one term, here `Unit` and `()`; the unglued-ends
representation `Oc × Bool` of PointingFloor, a chosen definition; injectivity of a
re-housing map, as a hypothesis where it is used; in the last block a step relation and a
count that it strictly raises, as hypotheses.

Not claimed. No minimum: the bill (host, one token, ends not glued) is a sufficient supply
for the statements below, and no comparison class or cost measure is fixed under which it
is least. Two-ness is the host's `false ≠ true` and is not derived. No statement says that
a step exists or that one must happen: the last block is conditional on a supplied step
relation. `Forced` is the predicate defined here and no more; its models are the pointed
witnessed relations of PointedInitiality, and the same statements over quivers with the
unglued-ends condition are not carried. The host is not removed and not priced.
-/

set_option autoImplicit false

namespace WitnessedDifference.Beginning

open Aleph.PointedRelations
open WitnessedDifference.PointingFloor
  (qRel endS endT glue quiver_token quiver_irrefl_iff own_ends_noloop)

/-! ## Support: the relation holds between ends only -/

/-- A place is an end when some occurrence starts or stops there. -/
def IsEnd {Oc V : Type} (s t : Oc → V) (v : V) : Prop := ∃ o, s o = v ∨ t o = v

/-- Supported: every place is an end. -/
def Supported {Oc V : Type} (s t : Oc → V) : Prop := ∀ v, IsEnd s t v

theorem related_are_ends {Oc V : Type} (s t : Oc → V) {x y : V} (h : qRel s t x y) :
    IsEnd s t x ∧ IsEnd s t y := by
  obtain ⟨o, hs, ht⟩ := h
  exact ⟨⟨o, Or.inl hs⟩, ⟨o, Or.inr ht⟩⟩

/-- A place that is no end is related to nothing, in either direction. -/
theorem unoccupied_unrelated {Oc V : Type} (s t : Oc → V) {v : V} (h : ¬ IsEnd s t v) :
    (∀ y, ¬ qRel s t v y) ∧ (∀ x, ¬ qRel s t x v) :=
  ⟨fun _ hr => h (related_are_ends s t hr).1, fun _ hr => h (related_are_ends s t hr).2⟩

/-- The ends are the image of the gluing of PointingFloor. -/
theorem isEnd_iff_glue {Oc V : Type} (s t : Oc → V) (v : V) :
    IsEnd s t v ↔ ∃ p, glue s t p = v := by
  constructor
  · rintro ⟨o, h | h⟩
    · exact ⟨(o, false), h⟩
    · exact ⟨(o, true), h⟩
  · rintro ⟨⟨o, b⟩, h⟩
    cases b
    · exact ⟨o, Or.inl h⟩
    · exact ⟨o, Or.inr h⟩

theorem supported_iff_glue_onto {Oc V : Type} (s t : Oc → V) :
    Supported s t ↔ ∀ v, ∃ p, glue s t p = v :=
  ⟨fun h v => (isEnd_iff_glue s t v).1 (h v), fun h v => (isEnd_iff_glue s t v).2 (h v)⟩

/-- Two ends are glued when they land on the same place. -/
def GlueKer {Oc V : Type} (s t : Oc → V) (p q : Oc × Bool) : Prop := glue s t p = glue s t q

/-- From ends modulo gluing to places. -/
def ofEnds {Oc V : Type} (s t : Oc → V) : Quot (GlueKer s t) → V :=
  Quot.lift (glue s t) (fun _ _ h => h)

/-- Distinct classes of ends are distinct places. -/
theorem ofEnds_injective {Oc V : Type} (s t : Oc → V) :
    ∀ u w : Quot (GlueKer s t), ofEnds s t u = ofEnds s t w → u = w := by
  intro u w
  induction u using Quot.ind with
  | _ p =>
    induction w using Quot.ind with
    | _ q => exact fun h => Quot.sound h

/-- The places are exactly the glued ends when, and only when, every place is an end. -/
theorem ofEnds_onto_iff_supported {Oc V : Type} (s t : Oc → V) :
    (∀ v, ∃ u, ofEnds s t u = v) ↔ Supported s t := by
  constructor
  · intro h v
    obtain ⟨u, hu⟩ := h v
    induction u using Quot.ind with
    | _ p => exact (isEnd_iff_glue s t v).2 ⟨p, hu⟩
  · intro h v
    obtain ⟨p, hp⟩ := (isEnd_iff_glue s t v).1 (h v)
    exact ⟨Quot.mk _ p, hp⟩

/-- Support can fail: one occurrence housed in `Option Bool` leaves `none` unoccupied. -/
theorem support_can_fail :
    ¬ Supported (fun _ : Unit => some false) (fun _ : Unit => some true) := by
  intro h
  obtain ⟨_, e | e⟩ := h none
  · exact nomatch (show some false = none from e)
  · exact nomatch (show some true = none from e)

/-! ## Re-housing: an injective change of places changes no relational fact -/

theorem rehouse_rel {Oc V V' : Type} (s t : Oc → V) (j : V → V')
    (hj : ∀ x y, j x = j y → x = y) (x y : V) :
    qRel (fun o => j (s o)) (fun o => j (t o)) (j x) (j y) ↔ qRel s t x y := by
  constructor
  · rintro ⟨o, hs, ht⟩
    exact ⟨o, hj _ _ hs, hj _ _ ht⟩
  · rintro ⟨o, hs, ht⟩
    exact ⟨o, congrArg j hs, congrArg j ht⟩

/-- Places added by a re-housing are unoccupied. -/
theorem rehouse_outside {Oc V V' : Type} (s t : Oc → V) (j : V → V') (v' : V')
    (h : ∀ x, j x ≠ v') : ¬ IsEnd (fun o => j (s o)) (fun o => j (t o)) v' := by
  rintro ⟨o, e | e⟩
  · exact h _ e
  · exact h _ e

/-- Irreflexivity does not see the housing. -/
theorem rehouse_irrefl {Oc V V' : Type} (s t : Oc → V) (j : V → V')
    (hj : ∀ x y, j x = j y → x = y) :
    Irrefl (qRel (fun o => j (s o)) (fun o => j (t o))) ↔ Irrefl (qRel s t) := by
  constructor
  · intro h x hx
    exact h (j x) ((rehouse_rel s t j hj x x).2 hx)
  · intro h z hz
    obtain ⟨o, hs, ht⟩ := hz
    have e : s o = t o := hj _ _ (hs.trans ht.symm)
    exact h (s o) ⟨o, rfl, e.symm⟩

/-- A map that merges the two ends of one occurrence makes a loop. -/
theorem merge_makes_loop {Oc V V' : Type} (s t : Oc → V) (j : V → V') (o : Oc)
    (h : j (s o) = j (t o)) :
    qRel (fun o => j (s o)) (fun o => j (t o)) (j (s o)) (j (s o)) :=
  ⟨o, rfl, h.symm⟩

/-- The map of the two unglued ends of one occurrence onto one place. -/
def collapse : Unit × Bool → Unit := fun _ => ()

/-- Injectivity is used: collapsing the two unglued ends of one occurrence onto one place
turns an irreflexive relation into one with a loop. -/
theorem collapse_not_rehousing :
    Irrefl (qRel (endS (Oc := Unit)) endT) ∧
      ¬ Irrefl (qRel (fun o : Unit => collapse (endS o)) (fun o : Unit => collapse (endT o))) :=
  ⟨(quiver_irrefl_iff endS endT).mpr own_ends_noloop,
   fun h => h () (merge_makes_loop endS endT collapse () rfl)⟩

/-- Surjectivity of `j` transfers support forward without requiring injectivity. -/
theorem rehouse_supported_of_surj {Oc V V' : Type} (s t : Oc → V) (j : V → V')
    (hs : Supported s t) (hon : ∀ v', ∃ x, j x = v') :
    Supported (fun o => j (s o)) (fun o => j (t o)) := by
  intro v'
  obtain ⟨x, hx⟩ := hon v'
  obtain ⟨o, e | e⟩ := hs x
  · exact ⟨o, Or.inl ((congrArg j e).trans hx)⟩
  · exact ⟨o, Or.inr ((congrArg j e).trans hx)⟩

/-- After an injective re-housing every place is an end exactly when the original was
supported and the map reaches every place. (Injectivity `hj` is used only in `→`.) -/
theorem rehouse_supported_iff {Oc V V' : Type} (s t : Oc → V) (j : V → V')
    (hj : ∀ x y, j x = j y → x = y) :
    Supported (fun o => j (s o)) (fun o => j (t o)) ↔
      Supported s t ∧ ∀ v', ∃ x, j x = v' := by
  constructor
  · intro h
    constructor
    · intro v
      obtain ⟨o, e | e⟩ := h (j v)
      · exact ⟨o, Or.inl (hj _ _ e)⟩
      · exact ⟨o, Or.inr (hj _ _ e)⟩
    · intro v'
      obtain ⟨o, e | e⟩ := h v'
      · exact ⟨s o, e⟩
      · exact ⟨t o, e⟩
  · rintro ⟨hs, hon⟩
    exact rehouse_supported_of_surj s t j hs hon

/-! ## One occurrence with unglued ends is an initial pointed witnessed relation -/

/-- With unglued ends nothing is glued: the gluing is the identity. -/
theorem own_ends_glue_id {Oc : Type} (p : Oc × Bool) : glue (endS (Oc := Oc)) endT p = p := by
  obtain ⟨o, b⟩ := p
  cases b <;> rfl

/-- With unglued ends every place is an end, whatever the occurrence sort. -/
theorem own_ends_supported (Oc : Type) : Supported (endS (Oc := Oc)) endT :=
  (supported_iff_glue_onto _ _).2 (fun v => ⟨v, own_ends_glue_id v⟩)

/-- With unglued ends no pair is related both ways, whatever the occurrence sort. The
statement `own_ends_a_o` of PointingFloor is about the designated pair of one token. -/
theorem own_ends_asymm (Oc : Type) :
    ∀ x y, qRel (endS (Oc := Oc)) endT x y → ¬ qRel (endS (Oc := Oc)) endT y x := by
  rintro x y ⟨o, hs, _⟩ ⟨o', _, ht'⟩
  exact Bool.noConfusion (congrArg Prod.snd (hs.trans ht'.symm))

/-- Unglued ends cannot form a self-edge. -/
theorem own_ends_irrefl (Oc : Type) : Irrefl (qRel (endS (Oc := Oc)) endT) :=
  fun x edge => own_ends_asymm Oc x x edge edge

/-- One occurrence, its two ends, the edge between them. -/
def oneOcc : PtdRel := ⟨Unit × Bool, qRel endS endT, endS (), endT (), quiver_token endS endT ()⟩

/-- The one-occurrence object has exactly one morphism into every pointed witnessed
relation. No irreflexivity is assumed of the target. -/
theorem oneOcc_initial : Initial oneOcc := by
  letI : DecidableEq oneOcc.X := inferInstanceAs (DecidableEq (Unit × Bool))
  apply initial_of_two_points oneOcc
  · decide
  · rintro ⟨⟨⟩, _ | _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro _ _ ⟨⟨⟩, left, right⟩
    exact ⟨left.symm, right.symm⟩

theorem oneOcc_ne : oneOcc.a ≠ oneOcc.b := initial_a_ne_b oneOcc_initial

theorem oneOcc_edge_iff (x y : oneOcc.X) : oneOcc.r x y ↔ x = oneOcc.a ∧ y = oneOcc.b :=
  initial_edge_iff oneOcc_initial x y

/-- The one-occurrence object and `d2` of PointedInitiality are isomorphic by the unique
morphisms: the same object in another housing of its two places. -/
theorem oneOcc_iso_d2 :
    ∃ (f : Hom oneOcc d2) (g : Hom d2 oneOcc), comp g f = idH oneOcc ∧ comp f g = idH d2 := by
  obtain ⟨f, _⟩ := oneOcc_initial d2
  obtain ⟨g, _⟩ := d2_initial oneOcc
  exact ⟨f, g, initial_unique oneOcc_initial _ _, initial_unique d2_initial _ _⟩

/-- Two occurrences, each with its own two ends; pointed at the first. -/
def twoOcc : PtdRel :=
  ⟨Bool × Bool, qRel endS endT, endS false, endT false, quiver_token endS endT false⟩

/-- Send both occurrences along the edge `false -> true` of `s2`. -/
def twoOccA : Hom twoOcc s2 :=
  ⟨fun p => p.2, rfl, rfl, by
    rintro x y ⟨o, hs, ht⟩
    subst hs
    subst ht
    exact Or.inl ⟨rfl, rfl⟩⟩

/-- Send the second occurrence along the reverse edge `true -> false` of `s2`. -/
def twoOccB : Hom twoOcc s2 :=
  ⟨fun p => cond p.1 (!p.2) p.2, rfl, rfl, by
    rintro x y ⟨o, hs, ht⟩
    subst hs
    subst ht
    cases o
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩⟩

theorem twoOccA_ne_twoOccB : twoOccA ≠ twoOccB := by
  intro e
  have h : twoOccA.f (true, false) = twoOccB.f (true, false) := by rw [e]
  exact Bool.noConfusion h

/-- A second occurrence breaks uniqueness: the two-occurrence object is not initial. -/
theorem twoOcc_not_initial : ¬ Initial twoOcc := by
  intro h
  obtain ⟨u, hu⟩ := h s2
  exact twoOccA_ne_twoOccB ((hu twoOccA).trans (hu twoOccB).symm)

/-! ## What holds in every model of the bill -/

/-- A fact is forced by a bill when it holds in every model of the bill. -/
def Forced {M : Type 1} (bill fact : M → Prop) : Prop := ∀ m, bill m → fact m

/-- One model of the bill in which the fact fails: the fact is not forced by that bill. -/
theorem not_forced_of_model {M : Type 1} (bill fact : M → Prop) (m : M) (hm : bill m)
    (hf : ¬ fact m) : ¬ Forced bill fact := fun h => hf (h m hm)

/-- The bill at the beginning, read on pointed witnessed relations: irreflexive. The
asserted pair is part of every `PtdRel`. -/
def beginningBill (P : PtdRel) : Prop := Irrefl P.r

/-- A third place: some place is neither designated point. -/
def HasThird (P : PtdRel) : Prop := ∃ x : P.X, x ≠ P.a ∧ x ≠ P.b

/-- A second edge: some related pair other than the asserted one. -/
def HasSecondEdge (P : PtdRel) : Prop := ∃ x y : P.X, P.r x y ∧ ¬ (x = P.a ∧ y = P.b)

theorem oneOcc_bill : beginningBill oneOcc :=
  fun x => (quiver_irrefl_iff endS endT).mpr own_ends_noloop x

theorem oneOcc_no_third : ¬ HasThird oneOcc := by
  rintro ⟨⟨u, b⟩, ha, hb⟩
  cases u
  cases b
  · exact ha rfl
  · exact hb rfl

theorem oneOcc_no_second_edge : ¬ HasSecondEdge oneOcc := by
  rintro ⟨x, y, hr, hn⟩
  exact hn ((oneOcc_edge_iff x y).1 hr)

/-- A third place is not forced by the bill at the beginning. -/
theorem third_not_forced : ¬ Forced beginningBill HasThird :=
  not_forced_of_model _ _ oneOcc oneOcc_bill oneOcc_no_third

/-- A second edge, in particular the reverse edge, is not forced by the bill at the
beginning. -/
theorem second_edge_not_forced : ¬ Forced beginningBill HasSecondEdge :=
  not_forced_of_model _ _ oneOcc oneOcc_bill oneOcc_no_second_edge

/-- The bill does not exclude them either: `s2`, with the reverse edge, and the wide object
on three points are models of the same bill. The bill leaves both questions open. -/
theorem bill_leaves_open :
    (∃ P, beginningBill P ∧ HasSecondEdge P) ∧ (∃ P, beginningBill P ∧ HasThird P) := by
  refine ⟨⟨s2, ?_, true, false, Or.inr ⟨rfl, rfl⟩, ?_⟩, ⟨wideObj 1, wideObj_irrefl 1, ?_⟩⟩
  · intro x hx
    cases x
    · rcases hx with h | h
      · exact Bool.noConfusion h.2
      · exact Bool.noConfusion h.1
    · rcases hx with h | h
      · exact Bool.noConfusion h.1
      · exact Bool.noConfusion h.2
  · intro h
    exact Bool.noConfusion h.1
  · exact ⟨⟨2, by decide⟩,
      fun h => absurd (congrArg Fin.val h) (by decide),
      fun h => absurd (congrArg Fin.val h) (by decide)⟩

/-- What the bill at the beginning does force: the two designated points differ. -/
theorem ne_forced : Forced beginningBill (fun P => P.a ≠ P.b) :=
  fun P hP e => hP P.a (e ▸ P.w)

/-- The beginning is in every model of its bill, injectively (delegates to
`d2_map_injective`). -/
theorem beginning_embeds (T : PtdRel) (hT : beginningBill T) (h : Hom oneOcc T) :
    ∀ x y : oneOcc.X, h.f x = h.f y → x = y := by
  let g : Hom d2 oneOcc :=
    ⟨fun b => ((), b), rfl, rfl, by
      rintro x y ⟨hx, hy⟩; subst hx; subst hy; exact quiver_token endS endT ()⟩
  rintro ⟨u, b⟩ ⟨u', b'⟩ e
  cases u; cases u'
  exact congrArg (fun k => ((), k)) (d2_map_injective hT (comp h g) b b' e)

/-! ## A step that strictly raises a count is again a one-way difference -/

/-- A step relation that strictly raises a count has no loop and relates no pair both
ways. The count is any `Nat`-valued function that the step raises. -/
theorem step_oneway {S : Type} (step : S → S → Prop) (mu : S → Nat)
    (hmu : ∀ x y, step x y → mu x < mu y) :
    (∀ x, ¬ step x x) ∧ (∀ x y, step x y → ¬ step y x) :=
  ⟨fun x h => Nat.lt_irrefl _ (hmu x x h),
   fun x y h h' => Nat.lt_irrefl _ (Nat.lt_trans (hmu x y h) (hmu y x h'))⟩

/-- Every such step carries a copy of the beginning: the pointed relation on the two
states of the step satisfies the bill, so every morphism from the one-occurrence object
into it is injective. -/
theorem step_carries_beginning {S : Type} (step : S → S → Prop) (mu : S → Nat)
    (hmu : ∀ x y, step x y → mu x < mu y) (s s' : S) (h : step s s') :
    beginningBill ⟨S, step, s, s', h⟩ ∧
      ∀ k : Hom oneOcc ⟨S, step, s, s', h⟩, ∀ x y, k.f x = k.f y → x = y :=
  ⟨(step_oneway step mu hmu).1,
   fun k => beginning_embeds ⟨S, step, s, s', h⟩ (step_oneway step mu hmu).1 k⟩

/-- "Add one" on `Nat`. -/
def succStep : Nat → Nat → Prop := fun x y => y = x + 1

/-- The hypothesis is satisfiable: "add one" strictly raises the identity count. -/
theorem succ_step_raises : ∀ x y : Nat, succStep x y → x < y :=
  fun x _ h => h ▸ Nat.lt_succ_self x

/-- The step relation on one state that relates it to itself. -/
def loopStep : Unit → Unit → Prop := fun _ _ => True

/-- Strictness is used: the looping step does not lower the constant count, and it has a
loop. With `≤` for `<` the first conclusion of `step_oneway` fails. -/
theorem loop_step_not_oneway :
    (∀ x y : Unit, loopStep x y → (fun _ : Unit => 0) x ≤ (fun _ : Unit => 0) y) ∧
      ¬ (∀ x : Unit, ¬ loopStep x x) :=
  ⟨fun _ _ _ => Nat.le_refl 0, fun h => h () trivial⟩

/-- The one-occurrence example realizes the diagonal law and the stored pair of the core interface. -/
def oneOccWitness : Aleph.Relation.Witnessed oneOcc.X :=
  Aleph.PointedRelations.witnessed oneOcc oneOcc_bill

theorem oneOccWitness_endpoints : oneOccWitness.left ≠ oneOccWitness.right :=
  Aleph.Relation.witnessed_endpoints_ne oneOccWitness

#print axioms ofEnds_injective
#print axioms ofEnds_onto_iff_supported
#print axioms rehouse_rel
#print axioms rehouse_irrefl
#print axioms rehouse_supported_of_surj
#print axioms rehouse_supported_iff
#print axioms oneOcc_initial
#print axioms oneOcc_iso_d2
#print axioms twoOcc_not_initial
#print axioms beginning_embeds
#print axioms step_oneway
#print axioms step_carries_beginning

end WitnessedDifference.Beginning

/-! ## Public theorem axiom census -/

#print axioms WitnessedDifference.Beginning.beginning_embeds
#print axioms WitnessedDifference.Beginning.bill_leaves_open
#print axioms WitnessedDifference.Beginning.collapse_not_rehousing
#print axioms WitnessedDifference.Beginning.isEnd_iff_glue
#print axioms WitnessedDifference.Beginning.loop_step_not_oneway
#print axioms WitnessedDifference.Beginning.merge_makes_loop
#print axioms WitnessedDifference.Beginning.ne_forced
#print axioms WitnessedDifference.Beginning.not_forced_of_model
#print axioms WitnessedDifference.Beginning.ofEnds_injective
#print axioms WitnessedDifference.Beginning.ofEnds_onto_iff_supported
#print axioms WitnessedDifference.Beginning.oneOccWitness_endpoints
#print axioms WitnessedDifference.Beginning.oneOcc_bill
#print axioms WitnessedDifference.Beginning.oneOcc_edge_iff
#print axioms WitnessedDifference.Beginning.oneOcc_initial
#print axioms WitnessedDifference.Beginning.oneOcc_iso_d2
#print axioms WitnessedDifference.Beginning.oneOcc_ne
#print axioms WitnessedDifference.Beginning.oneOcc_no_second_edge
#print axioms WitnessedDifference.Beginning.oneOcc_no_third
#print axioms WitnessedDifference.Beginning.own_ends_asymm
#print axioms WitnessedDifference.Beginning.own_ends_glue_id
#print axioms WitnessedDifference.Beginning.own_ends_irrefl
#print axioms WitnessedDifference.Beginning.own_ends_supported
#print axioms WitnessedDifference.Beginning.rehouse_irrefl
#print axioms WitnessedDifference.Beginning.rehouse_outside
#print axioms WitnessedDifference.Beginning.rehouse_rel
#print axioms WitnessedDifference.Beginning.rehouse_supported_iff
#print axioms WitnessedDifference.Beginning.related_are_ends
#print axioms WitnessedDifference.Beginning.second_edge_not_forced
#print axioms WitnessedDifference.Beginning.step_carries_beginning
#print axioms WitnessedDifference.Beginning.step_oneway
#print axioms WitnessedDifference.Beginning.succ_step_raises
#print axioms WitnessedDifference.Beginning.support_can_fail
#print axioms WitnessedDifference.Beginning.supported_iff_glue_onto
#print axioms WitnessedDifference.Beginning.third_not_forced
#print axioms WitnessedDifference.Beginning.twoOccA_ne_twoOccB
#print axioms WitnessedDifference.Beginning.twoOcc_not_initial
#print axioms WitnessedDifference.Beginning.unoccupied_unrelated
