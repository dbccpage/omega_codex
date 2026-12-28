import Aleph.«0.0.2.5.0.UnnamedStructure»
import WitnessedDifference.TwonessSupply
import Computation.ReachCertificate

/-!
# Reflective presentations and readout bridges

AuthorityEffect: None.

Renumbered from `0.0.2.5.4.Reflective.lean` and merged with
`0.0.2.5.5.ReflectionBridges.lean` (same namespace `Unnamed.Reflective`).
Generalizes the Boolean image model (`surjImageModel`, `surjImageModel_iso_bool`)
to any surjective `check : W → Bool`, showing `verdictImageModel` does not
depend mathematically on `Computation.ReachCertificate`.

External root note: `WitnessedDifference.TwonessSupply` and
`Computation.ReachCertificate` live under `fm/lean/Math/`.
-/

namespace Unnamed.Reflective

open WitnessedDifference.LocatedCellPrices
  (DecidedProp UniqueChoiceBool uniqueChoiceBool_iff_decided_readout)
open OmegaCodex.Computation.ReachCertificate
  (Word checkWord encodeInput swapRules swap_input_word swap_input_word_accepted
   malformed_input_refused wrong_target_refused)

/-- Any surjective `check : W → Bool` produces a two-element image model
isomorphic to `boolModel` (independent of `ReachCertificate`). -/
def surjImageModel {W : Type} (check : W → Bool)
    (w0 w1 : W) (h0 : check w0 = false) (h1 : check w1 = true) : Unpointed :=
  let Img := { b : Bool // Nonempty { w : W // check w = b } }
  let mk (b : Bool) : Img := match b with
    | false => ⟨false, ⟨⟨w0, h0⟩⟩⟩
    | true => ⟨true, ⟨⟨w1, h1⟩⟩⟩
  ⟨Img, ⟨fun v => mk (Bool.not v.val),
    (by rintro ⟨b, _⟩; apply Subtype.ext; cases b <;> rfl),
    (by rintro ⟨b, _⟩ e; cases b <;> exact Bool.noConfusion (congrArg Subtype.val e)),
    ⟨mk false, (by
      rintro ⟨b, _⟩
      cases b
      · exact Or.inl (Subtype.ext rfl)
      · exact Or.inr (Subtype.ext rfl))⟩⟩⟩

theorem surjImageModel_iso_bool {W : Type} (check : W → Bool)
    (w0 w1 : W) (h0 : check w0 = false) (h1 : check w1 = true) :
    IsIso (surjImageModel check w0 w1 h0 h1) boolModel :=
  ⟨Subtype.val, fun b => match b with
      | false => ⟨false, ⟨⟨w0, h0⟩⟩⟩
      | true => ⟨true, ⟨⟨w1, h1⟩⟩⟩,
    (by rintro ⟨b, _⟩; apply Subtype.ext; cases b <;> rfl),
    (by intro b; cases b <;> rfl),
    (by rintro ⟨b, _⟩; cases b <;> rfl)⟩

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

def VerdictOf (b : Bool) := { input : Word // checkWord input = b }

def accepted : VerdictOf true :=
  ⟨encodeInput swapRules [1, 2, 2] [2, 2, 1] [(0, 0), (0, 1)],
    swap_input_word.symm ▸ swap_input_word_accepted⟩

def refused : VerdictOf false :=
  ⟨[5, 0], malformed_input_refused⟩

/-- Witnesses nonemptiness of both verdict fibres alongside the identity iso on
`boolModel`; for the isomorphism of the checker's actual image with `boolModel`,
see `checker_image_iso`. -/
theorem checker_realizes_pair :
    IsIso boolModel boolModel ∧ Nonempty (VerdictOf false) ∧ Nonempty (VerdictOf true) :=
  ⟨⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, ⟨refused⟩, ⟨accepted⟩⟩

theorem checker_distinguishes_inputs :
    checkWord accepted.val ≠ checkWord refused.val := by
  rw [accepted.property, refused.property]
  decide

def VerdictImage := { b : Bool // Nonempty (VerdictOf b) }

def witnessedVerdict (b : Bool) : VerdictImage :=
  match b with
  | false => ⟨false, ⟨refused⟩⟩
  | true => ⟨true, ⟨accepted⟩⟩

/-- The actual image of the checker (instance of `surjImageModel`). -/
def verdictImageModel : Unpointed :=
  surjImageModel checkWord refused.val accepted.val refused.property accepted.property

def imageOf (w : Word) : VerdictImage := ⟨checkWord w, ⟨⟨w, rfl⟩⟩⟩

theorem checker_image_iso : IsIso verdictImageModel boolModel :=
  surjImageModel_iso_bool checkWord refused.val accepted.val refused.property accepted.property

theorem checker_image_receives : ∀ v : VerdictImage, ∃ w : Word, imageOf w = v := by
  rintro ⟨b, ⟨⟨w, hw⟩⟩⟩
  exact ⟨w, Subtype.ext hw⟩

/-- Both verdicts also occur on syntactically encoded inputs. The negative
example has a valid move list with a different requested target. -/
theorem checker_encoded_verdicts :
    ∃ positive negative : Word, imageOf positive = witnessedVerdict true ∧
      imageOf negative = witnessedVerdict false ∧
      negative = encodeInput swapRules [1, 2, 2] [2, 1, 2] [(0, 0), (0, 1)] := by
  refine ⟨accepted.val, _, Subtype.ext accepted.property, ?_, rfl⟩
  apply Subtype.ext
  exact (OmegaCodex.Computation.ReachCertificate.checkWord_encodeInput _ _ _ _).trans wrong_target_refused

end Unnamed.Reflective

#print axioms Unnamed.Reflective.surjImageModel_iso_bool
#print axioms Unnamed.Reflective.sum_models_pair
#print axioms Unnamed.Reflective.inductive_models_pair
#print axioms Unnamed.Reflective.prop_iso_iff_readout
#print axioms Unnamed.Reflective.prop_readout_of_unique_choice
#print axioms Unnamed.Reflective.prop_readout_iff_unique_choice
#print axioms Unnamed.Reflective.checker_realizes_pair
#print axioms Unnamed.Reflective.checker_distinguishes_inputs
#print axioms Unnamed.Reflective.checker_image_iso
#print axioms Unnamed.Reflective.checker_image_receives
#print axioms Unnamed.Reflective.checker_encoded_verdicts

