import Aleph.«0.0.2.5.0.UnnamedStructure»
import WitnessedDifference.TwonessSupply
import Computation.ReachCertificate

namespace Unnamed.Reflective

open WitnessedDifference.LocatedCellPrices (UniqueChoiceBool)
open OmegaCodex.Computation.ReachCertificate
  (Word checkWord encodeInput swapRules swap_input_word swap_input_word_accepted malformed_input_refused)

/-- The sum door, with exchange of injections. -/
def sumModel : Unpointed :=
  ⟨Unit ⊕ Unit, ⟨(fun | .inl _ => .inr () | .inr _ => .inl ()),
    (by rintro (⟨⟩ | ⟨⟩) <;> rfl),
    (by rintro (⟨⟩ | ⟨⟩) <;> intro h <;> nomatch h),
    ⟨.inl (), by rintro (⟨⟩ | ⟨⟩); exact Or.inl rfl; exact Or.inr rfl⟩⟩⟩

theorem sum_models_pair : IsIso sumModel boolModel :=
  @iso_bool sumModel (inferInstanceAs (DecidableEq (Unit ⊕ Unit)))

/-- The option door gives the same exchange with different constructors. -/
def optionModel : Unpointed :=
  ⟨Option Unit, ⟨(fun | none => some () | some _ => none),
    (by rintro (_ | ⟨⟩) <;> rfl),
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
  ⟨PropPair, ⟨propSwap, (by
    intro p
    apply Subtype.ext
    change (¬ ¬ p.val) = p.val
    have h : p.val = False ∨ p.val = True := p.property
    rcases h with e | e
    · exact (congrArg (fun q : Prop => ¬ ¬ q) e).trans
        ((propext ⟨fun h => h id, False.elim⟩).trans e.symm)
    · exact (congrArg (fun q : Prop => ¬ ¬ q) e).trans
        ((propext ⟨fun _ => True.intro, fun _ h => h True.intro⟩).trans e.symm)),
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

def VerdictOf (b : Bool) := { input : Word // checkWord input = b }

def accepted : VerdictOf true :=
  ⟨encodeInput swapRules [1, 2, 2] [2, 2, 1] [(0, 0), (0, 1)],
    swap_input_word.symm ▸ swap_input_word_accepted⟩

def refused : VerdictOf false :=
  ⟨[5, 0], malformed_input_refused⟩

theorem checker_realizes_pair :
    IsIso boolModel boolModel ∧ Nonempty (VerdictOf false) ∧ Nonempty (VerdictOf true) :=
  ⟨⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, ⟨refused⟩, ⟨accepted⟩⟩

theorem checker_distinguishes_inputs :
    checkWord accepted.val ≠ checkWord refused.val := by
  rw [accepted.property, refused.property]
  decide

end Unnamed.Reflective

#print axioms Unnamed.Reflective.sum_models_pair
#print axioms Unnamed.Reflective.inductive_models_pair
#print axioms Unnamed.Reflective.prop_iso_iff_readout
#print axioms Unnamed.Reflective.prop_readout_of_unique_choice
#print axioms Unnamed.Reflective.checker_realizes_pair
#print axioms Unnamed.Reflective.checker_distinguishes_inputs
