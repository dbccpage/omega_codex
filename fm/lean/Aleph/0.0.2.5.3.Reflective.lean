import Aleph.«0.0.2.5.0.UnnamedStructure»

/-!
AuthorityEffect: None.
-/

set_option autoImplicit false

namespace Aleph.Unpointed.Reflective

open WitnessedDifference.LocatedCellPrices
  (DecidedProp UniqueChoiceBool uniqueChoiceBool_iff_decided_readout)

/-- The sum door, with exchange of injections. -/
def sumModel : Unpointed :=
  ⟨Unit ⊕ Unit, ⟨(fun | .inl _ => .inr () | .inr _ => .inl ()),
    (by rintro (⟨⟩ | ⟨⟩) <;> intro h <;> nomatch h),
    ⟨.inl (), by rintro (⟨⟩ | ⟨⟩); exact Or.inl rfl; exact Or.inr rfl⟩⟩⟩

theorem sum_models_pair : IsIso sumModel boolModel :=
  @iso_bool sumModel (inferInstanceAs (DecidableEq (Unit ⊕ Unit)))

/-- The option door gives the same exchange with different constructors. -/
def optionModel : Unpointed :=
  ⟨Option Unit, ⟨(fun | none => some () | some _ => none),
    (by rintro (_ | ⟨⟩) <;> intro h <;> nomatch h),
    ⟨none, by rintro (_ | ⟨⟩); exact Or.inl rfl; exact Or.inr rfl⟩⟩⟩

theorem inductive_models_pair : IsIso optionModel boolModel :=
  @iso_bool optionModel (inferInstanceAs (DecidableEq (Option Unit)))

def PropPair := { P : Prop // P = False ∨ P = True }

def propFalse : PropPair := ⟨False, Or.inl rfl⟩
def propTrue : PropPair := ⟨True, Or.inr rfl⟩

def propSwap (p : PropPair) : PropPair :=
  ⟨¬ p.val, by
    have h : p.val = False ∨ p.val = True := p.property
    rcases h with e | e
    · exact Or.inr ((congrArg Not e).trans (propext ⟨fun _ => True.intro, fun _ => id⟩))
    · exact Or.inl ((congrArg Not e).trans (propext ⟨fun hn => hn True.intro, False.elim⟩))⟩

def propModel : Unpointed :=
  ⟨PropPair, ⟨propSwap,
    (by
      intro p h
      have he : (¬ p.val) = p.val := congrArg Subtype.val h
      have iff := Iff.of_eq he
      exact (fun x => iff.mpr x x) (iff.mp (fun x => iff.mpr x x))),
    ⟨propFalse, fun p => by
      have h : p.val = False ∨ p.val = True := p.property
      rcases h with e | e
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr (Subtype.ext (e.trans (propext ⟨fun _ h => h, fun _ => True.intro⟩)))⟩⟩⟩

/-- A readout distinguishes the two named propositions on their support. -/
def PropReadout : Prop :=
  ∃ f : PropPair → Bool,
    f propFalse = false ∧ f propTrue = true

/-- The reflection theorem uses the proposition pair's supplied
coverage. It needs a readout map, while the partner object itself does not. -/
theorem prop_iso_iff_readout : IsIso propModel boolModel ↔ PropReadout := by
  constructor
  · rintro ⟨f, g, inverse, _, _⟩
    change PropPair → Bool at f
    cases h : f propFalse
    · refine ⟨f, h, ?_⟩
      cases k : f propTrue
      · have e := (inverse propFalse).symm.trans
          ((congrArg g (h.trans k.symm)).trans (inverse propTrue))
        exact False.elim (Eq.mpr (congrArg Subtype.val e) True.intro)
      · exact rfl
    · refine ⟨fun p => !(f p), by simp [h], ?_⟩
      cases k : f propTrue
      · simp [k]
      · have e := (inverse propFalse).symm.trans
          ((congrArg g (h.trans k.symm)).trans (inverse propTrue))
        exact False.elim (Eq.mpr (congrArg Subtype.val e) True.intro)
  · rintro ⟨f, ff, ft⟩
    letI : DecidableEq PropPair := fun p q =>
      if h : f p = f q then
        isTrue (by
          rcases p.property with ep | ep <;> rcases q.property with eq | eq
          · exact Subtype.ext (ep.trans eq.symm)
          · have h1 : p = propFalse := Subtype.ext ep
            have h2 : q = propTrue := Subtype.ext eq
            rw [h1, h2, ff, ft] at h
            exact Bool.noConfusion h
          · have h1 : p = propTrue := Subtype.ext ep
            have h2 : q = propFalse := Subtype.ext eq
            rw [h1, h2, ff, ft] at h
            exact Bool.noConfusion h
          · exact Subtype.ext (ep.trans eq.symm))
      else isFalse (fun e => h (congrArg f e))
    exact @iso_bool propModel ‹DecidableEq PropPair›

theorem prop_readout_of_unique_choice (choose : UniqueChoiceBool) : PropReadout := by
  let label (p : PropPair) (b : Bool) : Prop := p.val = if b then True else False
  have total (p : PropPair) : ∃ b, label p b := by
    rcases p.property with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have unique (p : PropPair) (b c : Bool) (hb : label p b) (hc : label p c) : b = c := by
    cases b <;> cases c
    · rfl
    · exact False.elim (Eq.mpr (hb.symm.trans hc) True.intro)
    · exact False.elim (Eq.mpr (hc.symm.trans hb) True.intro)
    · rfl
  obtain ⟨f, hf⟩ := choose PropPair label total unique
  exact ⟨f, unique propFalse (f propFalse) false (hf propFalse) rfl,
    unique propTrue (f propTrue) true (hf propTrue) rfl⟩

/-- The two-proposition subtype pays exactly DER-400's decided readout
price. Membership in the subtype is the corresponding propositional decision. -/
theorem prop_readout_iff_unique_choice : PropReadout ↔ UniqueChoiceBool := by
  constructor
  · rintro ⟨f, hfalse, htrue⟩
    apply uniqueChoiceBool_iff_decided_readout.mpr
    let toPair (p : DecidedProp) : PropPair := ⟨p.val, p.property.symm⟩
    refine ⟨fun p => f (toPair p), fun p => ?_⟩
    change p.val ↔ f (toPair p) = true
    have property : p.val = True ∨ p.val = False := p.property
    rcases property with e | e
    · have h : toPair p = propTrue := Subtype.ext e
      rw [h, htrue]
      exact ⟨fun _ => rfl, fun _ => Eq.mpr e trivial⟩
    · have h : toPair p = propFalse := Subtype.ext e
      rw [h, hfalse]
      exact ⟨fun hp => False.elim (Eq.mp e hp), fun hft => Bool.noConfusion hft⟩
  · exact prop_readout_of_unique_choice

universe u

/-- The actual image of a Boolean reader. -/
def VerdictImage {W : Type u} (check : W → Bool) :=
  { b : Bool // ∃ w, check w = b }

def witnessedVerdict {W : Type u} {check : W → Bool}
    (onto : Function.Surjective check) (b : Bool) : VerdictImage check :=
  ⟨b, onto b⟩

def verdictImageModel {W : Type} {check : W → Bool}
    (onto : Function.Surjective check) : Unpointed :=
  ⟨VerdictImage check, ⟨fun v => witnessedVerdict onto (!v.val),
    (by rintro ⟨b, _⟩ e; cases b <;> exact Bool.noConfusion (congrArg Subtype.val e)),
    ⟨witnessedVerdict onto false, (by
      rintro ⟨b, _⟩
      cases b
      · exact Or.inl (Subtype.ext rfl)
      · exact Or.inr (Subtype.ext rfl))⟩⟩⟩

def imageOf {W : Type u} (check : W → Bool) (w : W) : VerdictImage check :=
  ⟨check w, ⟨w, rfl⟩⟩

theorem verdict_image_iso {W : Type} {check : W → Bool} (onto : Function.Surjective check) :
    IsIso (verdictImageModel onto) boolModel :=
  ⟨Subtype.val, witnessedVerdict onto, fun _ => Subtype.ext rfl, fun _ => rfl, fun _ => rfl⟩

theorem verdict_image_receives {W : Type u} (check : W → Bool) :
    Function.Surjective (imageOf check) := by
  rintro ⟨b, ⟨w, equation⟩⟩
  exact ⟨w, Subtype.ext equation⟩

end Aleph.Unpointed.Reflective

/-! ## Public theorem axiom census -/

#print axioms Aleph.Unpointed.Reflective.inductive_models_pair
#print axioms Aleph.Unpointed.Reflective.prop_iso_iff_readout
#print axioms Aleph.Unpointed.Reflective.prop_readout_iff_unique_choice
#print axioms Aleph.Unpointed.Reflective.prop_readout_of_unique_choice
#print axioms Aleph.Unpointed.Reflective.sum_models_pair
#print axioms Aleph.Unpointed.Reflective.verdict_image_iso
#print axioms Aleph.Unpointed.Reflective.verdict_image_receives
