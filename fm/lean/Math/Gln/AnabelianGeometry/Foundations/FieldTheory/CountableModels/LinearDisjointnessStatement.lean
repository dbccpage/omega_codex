import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CountableModels.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionTower

open B FrattiniFrame LabelledGroupData UltralimitFunctionField LevelPointProjections CountableModels

def LinearDisjointnessDegreeEq : Prop :=
  ∀ (K L A : Type) [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A] (p l : ℕ),
    CountableModelHypotheses K L A p l → ∀ (Md : Mod K L A) (E1 : IntermediateField Md.L1 Md.A1),
    FiniteDimensional Md.L1 E1 →
      FiniteDimensional L (IntermediateField.adjoin L (Md.jA '' (E1 : Set Md.A1))) ∧
      Module.finrank L (IntermediateField.adjoin L (Md.jA '' (E1 : Set Md.A1))) =
        Module.finrank Md.L1 E1

def TowerUnderConstantExtension : Prop :=
  ∀ (K L A : Type) [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A] (p l : ℕ),
    CountableModelHypotheses K L A p l → ∀ (Md : Mod K L A) (T : Set (HPlace Md.k1 Md.L1))
    (T' : Set (HPlace K L)), T.Finite → T' = Md.e '' T →
    (∀ y : twT Md.k1 Md.L1 Md.A1 l T, Md.jA (y : Md.A1) ∈ twT K L A l T') ∧
    ((twT K L A l T' : IntermediateField L A) : Set A) ⊆
      (IntermediateField.adjoin L (Md.jA '' ((twT Md.k1 Md.L1 Md.A1 l T : IntermediateField Md.L1 Md.A1) : Set Md.A1)) : Set A)

end ConstantExtensionTower
end G
end PadicSections
