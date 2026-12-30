import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.FiniteConstants

noncomputable section

namespace PadicSections
namespace G
namespace FiniteExtensionFunctionField₂

open IntermediateField

variable {ka E E₁ : Type} [Field ka] [Field E] [Field E₁] [Algebra ka E] [Algebra E E₁]
  [Algebra ka E₁] [IsScalarTower ka E E₁]

theorem finite_algebraicClosure_of_isFunField₂ [Finite ka] (hE : B.IsFunField ka E) [FiniteDimensional E E₁] :
    Finite (algebraicClosure ka E₁) := ConstantFieldFinite.const_finite hE.2.2

theorem isFunField_algebraicClosure_of_finite (hE : B.IsFunField ka E) [FiniteDimensional E E₁] :
    B.IsFunField (algebraicClosure ka E₁) E₁ := by
  obtain ⟨t, ht, htA⟩ := hE.2.1
  have hgen : Algebra.adjoin (algebraicClosure ka E₁)
      (Set.range (AlgHom.id (algebraicClosure ka E₁) E₁)) = ⊤ := by
    simp
  refine ⟨ConstantExtensionClosed.fg (c := algebraicClosure ka E₁) (k := algebraicClosure ka E₁) hE
      (AlgHom.id _ E₁) hgen,
    ⟨_, ConstantExtensionClosed.transc (c := algebraicClosure ka E₁) (k := algebraicClosure ka E₁) ht
      (AlgHom.id _ E₁), ConstantExtensionFunctionField.alg htA (AlgHom.id _ E₁) hgen⟩, ?_⟩
  intro a ha
  have h1 : IsIntegral ka a := isIntegral_trans (A := algebraicClosure ka E₁) a ha.isIntegral
  exact ⟨⟨a, mem_algebraicClosure_iff.2 h1.isAlgebraic⟩, rfl⟩

end FiniteExtensionFunctionField₂
end G
end PadicSections
