import Aleph.«0.0.2.5.0.UnnamedStructure»

/-!
# Presentations of the single-orbit free involution

AuthorityEffect: None.

Renumbered from `0.0.2.5.3.Presentations.lean` after merging
`0.0.2.5.2.ApartnessFibres.lean` into `0.0.2.5.1.ApartFirst.lean`.
Note: `occurrence_roundtrips` takes an explicit basepoint `a : X` because
`Ends.oneOrbit` lives in `Prop` and cannot eliminate directly into
`UnorderedOccurrence X : Type` (even though `occurrence_independent` shows
the output does not depend on `a`).
-/

namespace Unnamed.Presentations

open Aleph.PointedRelations (S2)

/-- The Boolean partner graph is exactly the symmetric relation of DER-102. -/
theorem bool_graph_iff_s2 :
    ∀ x y : Bool, y = boolModel.ends.swap x ↔ S2 x y := by
  change ∀ x y : Bool, y = Bool.not x ↔ S2 x y
  unfold S2
  decide

/-- In this one-orbit grammar, involutivity is a consequence of
freeness and exhaustive coverage. This is a field elimination. -/
theorem free_single_orbit_is_involutive {X : Type} (swap : X → X)
    (free : ∀ x, swap x ≠ x) (oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a) :
    ∀ x, swap (swap x) = x := by
  obtain ⟨a, covers⟩ := oneOrbit
  have ha : swap (swap a) = a :=
    (covers (swap (swap a))).elim id (fun h => False.elim (free (swap a) h))
  intro x
  rcases covers x with hx | hx
  · simpa only [hx] using ha
  · rw [hx, ha]

def labelAt {X : Type} (e : Ends X) (a : X) : PairLabel X :=
  ⟨a, e.swap a, (e.free a).symm, Ends.coverAt e a⟩

/-- Recover the partner as data on a carrier with decidable equality.
The resulting map does not depend on the representative of the quotient. -/
def partnerOf {X : Type} [DecidableEq X] :
    UnorderedOccurrence X → Ends X :=
  Quot.lift Ends.ofLabel (by
    intro p q same
    have swaps (l : PairLabel X) : (Ends.ofLabel l).swap l.a = l.b ∧
        (Ends.ofLabel l).swap l.b = l.a := by
      constructor
      · simp [Ends.ofLabel]
      · simp [Ends.ofLabel, l.distinct.symm]
    have hw : (Ends.ofLabel p).swap = (Ends.ofLabel q).swap := by
      funext x
      rcases same with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases p.covers x with hx | hx
      · rw [hx, (swaps p).1, ha, hb, (swaps q).1]
      · rw [hx, (swaps p).2, ha, hb, (swaps q).2]
      · rw [hx, (swaps p).1, ha, hb, (swaps q).2]
      · rw [hx, (swaps p).2, ha, hb, (swaps q).1]
    cases p' : Ends.ofLabel p
    cases q' : Ends.ofLabel q
    rw [p', q'] at hw
    cases hw
    rfl)

def occurrenceAt {X : Type} (e : Ends X) (a : X) : UnorderedOccurrence X :=
  Quot.mk SamePair (labelAt e a)

theorem occurrence_independent {X : Type} (e : Ends X) (a b : X) :
    occurrenceAt e a = occurrenceAt e b := by
  apply Quot.sound (r := SamePair)
  rcases (labelAt e a).covers b with h | h
  · exact Or.inl ⟨h.symm, congrArg e.swap h.symm⟩
  · exact Or.inr ⟨((congrArg e.swap h).trans (e.invol a)).symm, h.symm⟩

/-- Basepoint-indexed roundtrip between `UnorderedOccurrence X` and `Ends X`. -/
theorem occurrence_roundtrips {X : Type} [DecidableEq X]
    (q : UnorderedOccurrence X) (e : Ends X) (a : X) :
    occurrenceAt (partnerOf q) a = q ∧ partnerOf (occurrenceAt e a) = e := by
  constructor
  · induction q using Quot.ind with
    | _ p =>
      change occurrenceAt (Ends.ofLabel p) a = Quot.mk SamePair p
      rw [occurrence_independent _ a p.a]
      apply Quot.sound (r := SamePair)
      exact Or.inl ⟨rfl, by simp [labelAt, Ends.ofLabel]⟩
  · have h : (partnerOf (occurrenceAt e a)).swap = e.swap := by
      funext x
      have hx := (labelAt e a).covers x
      change x = a ∨ x = e.swap a at hx
      rcases hx with hx | hx
      · subst x
        change (if a = a then e.swap a else a) = e.swap a
        exact if_pos rfl
      · subst x
        change (if e.swap a = a then e.swap a else a) = e.swap (e.swap a)
        rw [e.invol, if_neg (e.free a)]
    cases he : partnerOf (occurrenceAt e a)
    cases h' : e
    rw [he, h'] at h
    cases h
    rfl

/-- Decidability at the source is exactly what is needed to get a map
class into the Boolean object. Quotient induction takes place in Prop. -/
theorem maps_to_bool_iff_decidable (p : Unpointed) :
    Nonempty (MapClass p boolModel) ↔ Nonempty (DecidableEq p.H) := by
  constructor
  · rintro ⟨q⟩
    induction q using Quot.ind with
    | _ f =>
      obtain ⟨a, _⟩ := p.ends.oneOrbit
      have different : f.f (p.ends.swap a) ≠ f.f a :=
        fun h => boolModel.ends.free (f.f a) ((f.commutes a).symm.trans h)
      have injective (x y : p.H) (h : f.f x = f.f y) : x = y := by
        rcases (labelAt p.ends a).covers x with hx | hx <;>
          rcases (labelAt p.ends a).covers y with hy | hy
        · exact hx.trans hy.symm
        · exact False.elim (different ((congrArg f.f hy).symm.trans (h.symm.trans (congrArg f.f hx))))
        · exact False.elim (different ((congrArg f.f hx).symm.trans (h.trans (congrArg f.f hy))))
        · exact hx.trans hy.symm
      let read (x : p.H) : Bool := f.f x
      exact ⟨fun x y =>
        if h : read x = read y then isTrue (injective x y h)
        else isFalse (fun eq => h (congrArg read eq))⟩
  · rintro ⟨de⟩
    obtain ⟨q, _⟩ := @unique_map_class p boolModel de
    exact ⟨q⟩

end Unnamed.Presentations

#print axioms Unnamed.Presentations.bool_graph_iff_s2
#print axioms Unnamed.Presentations.free_single_orbit_is_involutive
#print axioms Unnamed.Presentations.occurrence_independent
#print axioms Unnamed.Presentations.occurrence_roundtrips
#print axioms Unnamed.Presentations.maps_to_bool_iff_decidable

