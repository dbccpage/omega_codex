import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs

noncomputable section

namespace PadicSections
namespace G
namespace BackAndForthGame

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness CurveSequenceStatements UltralimitFunctionField

def SecondAuxiliaryStatement₂ : Prop :=
  ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ (n : ℕ) (s t : ℕ → MarkedFamilyMember F) (hs : ∀ i, (s i).s = n) (ht : ∀ i, (t i).s = n),
    (∀ i, FrameLevelRelation.rel (fr F U) i (F.m + i) (s i) (t i)) →
    ∀ (D : GeneralUltralimitData F U fun i => (s i).i) (D' : GeneralUltralimitData F U fun i => (t i).i)
      (cl : Finset (HPlace (UP U (kS F)) D.Sf) → Set (HPlace (UP U (kS F)) D.Sf))
      (cl' : Finset (HPlace (UP U (kS F)) D'.Sf) → Set (HPlace (UP U (kS F)) D'.Sf)),
      (∀ x, (cl x).Countable) → (∀ x, (cl' x).Countable) →
    ∃ (z : ℕ → HPlace (UP U (kS F)) D.Sf) (z' : ℕ → HPlace (UP U (kS F)) D'.Sf),
      Function.Injective z ∧ Function.Injective z' ∧
      (∀ N, z N ∉ labelledPlaces (fun c => D.pl (GeneralLabelSequence F _ c)) (fun a => D.pl (PS F s hs a))) ∧
      (∀ N, z' N ∉ labelledPlaces (fun c => D'.pl (GeneralLabelSequence F _ c)) (fun a => D'.pl (PS F t ht a))) ∧
      (open Classical in ∀ N, cl ((Finset.range N).image z) ⊆
        labelledPlaces (fun c => D.pl (GeneralLabelSequence F _ c)) (fun a => D.pl (PS F s hs a)) ∪ Set.range z) ∧
      (open Classical in ∀ N, cl' ((Finset.range N).image z') ⊆
        labelledPlaces (fun c => D'.pl (GeneralLabelSequence F _ c)) (fun a => D'.pl (PS F t ht a)) ∪ Set.range z') ∧
      ∀ N j, Same
        (dat (UP U (kS F)) D.Sf D.As F.l F.m F.b j (fun c => D.pl (GeneralLabelSequence F _ c)) D.nuL
          (mk U fun i => F.ze (s i).i) (AppendedPlaces (fun a => D.pl (PS F s hs a)) z N))
        (dat (UP U (kS F)) D'.Sf D'.As F.l F.m F.b j (fun c => D'.pl (GeneralLabelSequence F _ c)) D'.nuL
          (mk U fun i => F.ze (t i).i) (AppendedPlaces (fun a => D'.pl (PS F t ht a)) z' N))

end BackAndForthGame
end G
end PadicSections
