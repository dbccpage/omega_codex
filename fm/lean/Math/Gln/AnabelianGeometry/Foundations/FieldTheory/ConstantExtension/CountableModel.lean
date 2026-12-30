import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Models

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

def C0 : Prop :=
  ∀ (KK F : Type) [Field KK] [Field F] [Algebra KK F], IsAlgClosed KK → IsFunField KK F →
  ∀ (Y : Set KK) (Z : Set (HPlace KK F)), Y.Countable → Z.Countable →
    ∃ (k1 F1 : Type) (_ : Field k1) (_ : Field F1) (_ : Algebra k1 KK) (_ : Algebra k1 F1)
      (_ : Algebra F1 F) (_ : Algebra k1 F) (_ : IsScalarTower k1 KK F) (_ : IsScalarTower k1 F1 F),
      IsModel k1 KK F1 F ∧ Countable k1 ∧ Y ⊆ Set.range (algebraMap k1 KK) ∧
        ∀ V ∈ Z, ¬ Off (F1 := F1) V

end UltralimitFunctionField
end G
end PadicSections
