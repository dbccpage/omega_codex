/-!
# Aleph.«0.4.4.0.24.CosmosBeginningChecks»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/CosmosBeginningChecks.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
`import WitnessedDifference.PointedInitiality` does not resolve in this package. The declarations that needed it are not a proof of that missing target.
-/
/-!
# Cosmos beginning checks (2026-11-11)

Core-only checks for the note `FIRST_50_STEPS.md` (Library folder `cosmos_beginning/`).
Compile from the omega_codex root with `lake env lean <this file>`.
Imports `WitnessedDifference.PointedInitiality` (DER-102) for `PtdRel`, `Hom`, `Initial`,
`d2`, `s2`. Nothing here is registered in the DAG; no id is used.

Layer: formal distinction only. No operational specification and no performed witnessing.

What is checked.

* Section A, support. A quiver `(Oc, V, s, t)` is an occurrence sort, a place sort and two
  end maps. A place that is the end of no occurrence is related to nothing
  (`unoccupied_unrelated`); the relation lives on ends (`related_are_ends`); the place sort
  is in bijection with the ends modulo gluing exactly when every place is an end
  (`ofEnds_injective`, `ofEnds_onto_iff_supported`).
* Section B, re-housing. Moving the places along an injective map changes no relational
  fact (`rehouse_rel`, `rehouse_irrefl`), adds only unoccupied places (`rehouse_outside`),
  and a map that merges the two ends of one occurrence makes a loop (`merge_makes_loop`):
  merging is an identification, not a change of housing.
* Section C, the one-occurrence object. One occurrence with its two ends unglued is an
  initial pointed witnessed relation (`oneOcc_initial`), is supported, irreflexive and
  one-way; with two occurrences initiality fails (`twoOcc_not_initial`).
* Section D, forcing. `Forced bill fact` is "the fact holds in every model of the bill".
  A model of a bill in which a fact fails shows the fact is not forced by that bill
  (`not_forced_of_model`); instance: a second occurrence is not forced by the bill of the
  one-occurrence object (`second_occurrence_not_forced`).
* Section E, steps. A step relation that strictly raises a `Nat` measure is one-way on
  every pair it relates and has no loop (`step_oneway`), and the unique map from the
  one-occurrence object onto any such step is injective (`step_carries_beginning`).

No minimum is claimed. Comparison class where one is named: pointed witnessed relations
with point- and edge-preserving maps (the class of DER-102).
-/

namespace CosmosBeginning

open WitnessedDifference.PointedInitiality

/-! ## A. Support: the relation lives on ends -/

/-- The relation of a quiver: `x` to `y` when some occurrence runs from `x` to `y`. -/
def qRel {Oc V : Type} (s t : Oc → V) : V → V → Prop := fun x y => ∃ o, s o = x ∧ t o = y

/-- A place is an end when some occurrence starts or stops there. -/
def IsEnd {Oc V : Type} (s t : Oc → V) (v : V) : Prop := ∃ o, s o = v ∨ t o = v

/-- Supported: every place is an end. No place exists apart from an occurrence. -/
def Supported {Oc V : Type} (s t : Oc → V) : Prop := ∀ v, IsEnd s t v

/-- The end map: each occurrence has two ends, indexed by `Bool`. -/
def glue {Oc V : Type} (s t : Oc → V) (p : Oc × Bool) : V := cond p.2 (t p.1) (s p.1)

theorem related_are_ends {Oc V : Type} (s t : Oc → V) {x y : V} (h : qRel s t x y) :
    IsEnd s t x ∧ IsEnd s t y := by
  obtain ⟨o, hs, ht⟩ := h
  exact ⟨⟨o, Or.inl hs⟩, ⟨o, Or.inr ht⟩⟩

/-- A place that is no end is related to nothing, in either direction. -/
theorem unoccupied_unrelated {Oc V : Type} (s t : Oc → V) {v : V} (h : ¬ IsEnd s t v) :
    (∀ y, ¬ qRel s t v y) ∧ (∀ x, ¬ qRel s t x v) :=
  ⟨fun _ hr => h (related_are_ends s t hr).1, fun _ hr => h (related_are_ends s t hr).2⟩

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

/-- Distinct classes of ends are distinct places. Uses `Quot.sound`. -/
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

/-! ## B. Re-housing: an injective change of places changes no relational fact -/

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
    (∀ z, ¬ qRel (fun o => j (s o)) (fun o => j (t o)) z z) ↔ (∀ x, ¬ qRel s t x x) := by
  constructor
  · intro h x hx
    exact h (j x) ((rehouse_rel s t j hj x x).2 hx)
  · intro h z hz
    obtain ⟨o, hs, ht⟩ := hz
    have e : s o = t o := hj _ _ (hs.trans ht.symm)
    exact h (s o) ⟨o, rfl, e.symm⟩

/-- A map that merges the two ends of one occurrence makes a loop: an identification,
not a re-housing. -/
theorem merge_makes_loop {Oc V V' : Type} (s t : Oc → V) (j : V → V') (o : Oc)
    (h : j (s o) = j (t o)) :
    qRel (fun o => j (s o)) (fun o => j (t o)) (j (s o)) (j (s o)) :=
  ⟨o, rfl, h.symm⟩

/-- Supported re-housings are the onto ones: after an injective re-housing every place is an
end exactly when the original was supported and the map reaches every place. -/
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
  · rintro ⟨hs, hon⟩ v'
    obtain ⟨x, hx⟩ := hon v'
    obtain ⟨o, e | e⟩ := hs x
    · exact ⟨o, Or.inl ((congrArg j e).trans hx)⟩
    · exact ⟨o, Or.inr ((congrArg j e).trans hx)⟩

/-! ## C. One occurrence with unglued ends is the initial pointed witnessed relation -/

/-- The source end of an occurrence, kept apart from every other end. -/
def endS {Oc : Type} (o : Oc) : Oc × Bool := (o, false)

/-- The target end of an occurrence. -/
def endT {Oc : Type} (o : Oc) : Oc × Bool := (o, true)

/-- With unglued ends nothing is glued: the end map is the identity. -/
theorem ownEnds_glue_id {Oc : Type} (p : Oc × Bool) : glue (endS (Oc := Oc)) endT p = p := by
  obtain ⟨o, b⟩ := p
  cases b <;> rfl

/-- With unglued ends every place is an end, whatever the occurrence sort. -/
theorem ownEnds_supported (Oc : Type) : Supported (endS (Oc := Oc)) endT :=
  (supported_iff_glue_onto _ _).2 (fun v => ⟨v, ownEnds_glue_id v⟩)

/-- With unglued ends there is no loop, whatever the occurrence sort. -/
theorem ownEnds_irrefl (Oc : Type) : ∀ x, ¬ qRel (endS (Oc := Oc)) endT x x := by
  rintro x ⟨o, hs, ht⟩
  exact Bool.noConfusion (congrArg Prod.snd (hs.trans ht.symm))

/-- With unglued ends no pair is related both ways. -/
theorem ownEnds_oneway (Oc : Type) :
    ∀ x y, qRel (endS (Oc := Oc)) endT x y → ¬ qRel (endS (Oc := Oc)) endT y x := by
  rintro x y ⟨o, hs, _⟩ ⟨o', _, ht'⟩
  exact Bool.noConfusion (congrArg Prod.snd (hs.trans ht'.symm))

/-- One occurrence, its two ends, the edge between them. -/
def oneOcc : PtdRel :=
  ⟨Unit × Bool, qRel endS endT, endS (), endT (), ⟨(), rfl, rfl⟩⟩

/-- The one-occurrence object has exactly one morphism into every pointed witnessed
relation. No irreflexivity is assumed of the target. -/
theorem oneOcc_initial : Initial oneOcc := by
  intro T
  refine ⟨⟨fun p => cond p.2 T.b T.a, rfl, rfl, ?_⟩, ?_⟩
  · rintro x y ⟨o, hs, ht⟩
    subst hs
    subst ht
    exact T.w
  · intro h'
    apply hom_ext
    funext p
    obtain ⟨u, b⟩ := p
    cases u
    cases b
    · exact h'.ha
    · exact h'.hb

theorem oneOcc_ne : oneOcc.a ≠ oneOcc.b := initial_a_ne_b oneOcc_initial

theorem oneOcc_edge_iff (x y : oneOcc.X) : oneOcc.r x y ↔ x = oneOcc.a ∧ y = oneOcc.b :=
  initial_edge_iff oneOcc_initial x y

/-- Two occurrences, each with its own two ends; pointed at the first. -/
def twoOcc : PtdRel :=
  ⟨Bool × Bool, qRel endS endT, endS false, endT false, ⟨false, rfl, rfl⟩⟩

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

/-! ## D. Forcing: what holds in every model of a bill -/

/-- A fact is forced by a bill when it holds in every model of the bill. -/
def Forced {M : Type 1} (bill fact : M → Prop) : Prop := ∀ m, bill m → fact m

/-- One model of the bill in which the fact fails: the fact is not forced. In particular
a model of its own bill forces nothing that fails in it. -/
theorem not_forced_of_model {M : Type 1} (bill fact : M → Prop) (m : M) (hm : bill m)
    (hf : ¬ fact m) : ¬ Forced bill fact := fun h => hf (h m hm)

/-- The bill at the beginning, read on pointed witnessed relations: irreflexive. (The asserted
pair is part of every `PtdRel`.) -/
def beginningBill (P : PtdRel) : Prop := Irrefl P.r

/-- A third place: some place is neither designated point. -/
def HasThird (P : PtdRel) : Prop := ∃ x : P.X, x ≠ P.a ∧ x ≠ P.b

/-- A second edge: some related pair other than the asserted one. -/
def HasSecondEdge (P : PtdRel) : Prop := ∃ x y : P.X, P.r x y ∧ ¬ (x = P.a ∧ y = P.b)

theorem oneOcc_bill : beginningBill oneOcc := ownEnds_irrefl Unit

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

/-- A second edge (in particular the reverse edge) is not forced by the bill at the
beginning. -/
theorem second_edge_not_forced : ¬ Forced beginningBill HasSecondEdge :=
  not_forced_of_model _ _ oneOcc oneOcc_bill oneOcc_no_second_edge

/-- What the bill at the beginning does force: the two designated points differ, and the
asserted edge is not a loop. -/
theorem ne_forced : Forced beginningBill (fun P => P.a ≠ P.b) :=
  fun P hP e => hP P.a (e ▸ P.w)

/-- The beginning is in every model of its bill, injectively: the unique map from the
one-occurrence object is injective. -/
theorem beginning_embeds (T : PtdRel) (hT : beginningBill T) (h : Hom oneOcc T) :
    ∀ x y : oneOcc.X, h.f x = h.f y → x = y := by
  have hne : T.a ≠ T.b := ne_forced T hT
  rintro ⟨u, b⟩ ⟨u', b'⟩ e
  cases u
  cases u'
  cases b <;> cases b'
  · rfl
  · exact absurd ((h.ha.symm.trans e).trans h.hb) hne
  · exact absurd ((h.hb.symm.trans e).trans h.ha) (fun k => hne k.symm)
  · rfl

/-! ## E. A step is again a one-way difference -/

/-- A step relation that strictly raises a measure has no loop and relates no pair both
ways. No clock is used: the measure is any `Nat`-valued count that the step raises. -/
theorem step_oneway {S : Type} (step : S → S → Prop) (mu : S → Nat)
    (hmu : ∀ x y, step x y → mu x < mu y) :
    (∀ x, ¬ step x x) ∧ (∀ x y, step x y → ¬ step y x) :=
  ⟨fun x h => Nat.lt_irrefl _ (hmu x x h),
   fun x y h h' => Nat.lt_irrefl _ (Nat.lt_trans (hmu x y h) (hmu y x h'))⟩

/-- Every such step carries a copy of the beginning: the pointed relation on the two
states of the step satisfies the bill at the beginning, so the unique map from the
one-occurrence object into it is injective. -/
theorem step_carries_beginning {S : Type} (step : S → S → Prop) (mu : S → Nat)
    (hmu : ∀ x y, step x y → mu x < mu y) (s s' : S) (h : step s s') :
    beginningBill ⟨S, step, s, s', h⟩ ∧
      ∀ k : Hom oneOcc ⟨S, step, s, s', h⟩, ∀ x y, k.f x = k.f y → x = y :=
  ⟨(step_oneway step mu hmu).1,
   fun k => beginning_embeds ⟨S, step, s, s', h⟩ (step_oneway step mu hmu).1 k⟩

end CosmosBeginning

section AxiomReport
open CosmosBeginning
#print axioms related_are_ends
#print axioms unoccupied_unrelated
#print axioms isEnd_iff_glue
#print axioms supported_iff_glue_onto
#print axioms ofEnds_injective
#print axioms ofEnds_onto_iff_supported
#print axioms rehouse_rel
#print axioms rehouse_outside
#print axioms rehouse_irrefl
#print axioms merge_makes_loop
#print axioms rehouse_supported_iff
#print axioms ownEnds_glue_id
#print axioms ownEnds_supported
#print axioms ownEnds_irrefl
#print axioms ownEnds_oneway
#print axioms oneOcc_initial
#print axioms oneOcc_ne
#print axioms oneOcc_edge_iff
#print axioms twoOccA_ne_twoOccB
#print axioms twoOcc_not_initial
#print axioms not_forced_of_model
#print axioms oneOcc_bill
#print axioms oneOcc_no_third
#print axioms oneOcc_no_second_edge
#print axioms third_not_forced
#print axioms second_edge_not_forced
#print axioms ne_forced
#print axioms beginning_embeds
#print axioms step_oneway
#print axioms step_carries_beginning
end AxiomReport
