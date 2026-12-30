import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionModels

open B FrattiniFrame LabelledGroupData UltralimitFunctionField LevelPointProjections CountableModels

def ConstantExtensionLayersCorrespond : Prop :=
  ∀ (K L A : Type) [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A] (p l : ℕ),
    CountableModelHypotheses K L A p l → ∀ (Md : Mod K L A),
    (∀ E1 : IntermediateField Md.L1 Md.A1, FiniteDimensional Md.L1 E1 →
      FiniteDimensional L (IntermediateField.adjoin L (Md.jA '' (E1 : Set Md.A1))) ∧
      Module.finrank L (IntermediateField.adjoin L (Md.jA '' (E1 : Set Md.A1))) =
        Module.finrank Md.L1 E1) ∧
    ∀ (T : Set (HPlace Md.k1 Md.L1)) (T' : Set (HPlace K L)), T.Finite → T' = Md.e '' T → ∀ j,
      ((fun y : twT K L A l T' => (y : A)) '' (FrattiniLayerField K L A l j T' : Set (twT K L A l T'))) =
        (IntermediateField.adjoin L (Md.jA '' ((fun y : twT Md.k1 Md.L1 Md.A1 l T => (y : Md.A1)) ''
          (FrattiniLayerField Md.k1 Md.L1 Md.A1 l j T : Set (twT Md.k1 Md.L1 Md.A1 l T)))) : Set A)

def ConstantExtensionRestrictionIso : Prop :=
  ∀ (K L A : Type) [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A] (p l : ℕ),
    CountableModelHypotheses K L A p l → ∀ (Md : Mod K L A) (T : Set (HPlace Md.k1 Md.L1))
    (T' : Set (HPlace K L)), T.Finite → T' = Md.e '' T →
    (∀ y : twT Md.k1 Md.L1 Md.A1 l T, ∃ y' : twT K L A l T', (y' : A) = Md.jA (y : Md.A1)) ∧
    ∃ rh : towerGaloisGroup₂ K L A l T' ≃* towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 l T, Continuous rh ∧ Continuous rh.symm ∧
      IsModelRestriction l Md rh.toMonoidHom

def AuxiliaryStatementFifteen : Prop :=
  ∀ (K L A : Type) [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A] (p l m b n s : ℕ)
    (Q : Type) [Group Q], CountableModelHypotheses K L A p l → ∀ (Md : Mod K L A)
    (S1 : Fin n → HPlace Md.k1 Md.L1) (P1 : Fin s → HPlace Md.k1 Md.L1) (ze1 : Md.k1)
    (nu : towerGaloisGroup₂ K L A l (Set.range (Md.e ∘ S1)) →* Q)
    (rh : towerGaloisGroup₂ K L A l (Set.range (Md.e ∘ S1)) ≃* towerGaloisGroup₂ Md.k1 Md.L1 Md.A1 l (Set.range S1)),
    IsModelRestriction l Md rh.toMonoidHom →
    FramedObjectHypotheses (A := A) l m b (Md.e ∘ S1) nu (algebraMap Md.k1 K ze1) (Md.e ∘ P1) →
    FramedObjectHypotheses (A := Md.A1) l m b S1 (nu.comp rh.symm.toMonoidHom) ze1 P1 ∧
    ∀ j, Same (dat K L A l m b j (Md.e ∘ S1) nu (algebraMap Md.k1 K ze1) (Md.e ∘ P1))
      (dat Md.k1 Md.L1 Md.A1 l m b j S1 (nu.comp rh.symm.toMonoidHom) ze1 P1)

end ConstantExtensionModels
end G
end PadicSections
