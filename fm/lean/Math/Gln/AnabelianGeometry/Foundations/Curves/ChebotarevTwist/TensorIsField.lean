import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.LinearDisjoint

namespace PadicSections
namespace G
namespace ConstantTensorIsField

open scoped TensorProduct

theorem isField {c E₁ : Type} [Field c] [Finite c] [Field E₁] [Algebra c E₁]
    (hcl : ∀ x : E₁, IsAlgebraic c x → x ∈ Set.range (algebraMap c E₁)) :
    IsField (AlgebraicClosure c ⊗[c] E₁) := by
  let Ω := AlgebraicClosure E₁
  let fa : AlgebraicClosure c →ₐ[c] Ω := IsAlgClosed.lift
  have halg : Algebra.IsAlgebraic c fa.fieldRange := ⟨fun x => by
    obtain ⟨y, hy⟩ := x.2
    have h1 : IsAlgebraic c (fa y) := (Algebra.IsAlgebraic.isAlgebraic y).algHom fa
    rw [show fa y = (x : Ω) from hy] at h1
    exact (isAlgebraic_algHom_iff fa.fieldRange.val fa.fieldRange.val.injective).1 h1⟩
  have H := ConstantLinearDisjoint.linearDisjoint_of_isAlgebraic (E₁ := E₁) hcl fa.fieldRange
  have hF := H.isField_of_isAlgebraic (Or.inl halg)
  exact (Algebra.TensorProduct.congr (AlgEquiv.ofInjectiveField fa)
    (AlgEquiv.refl : E₁ ≃ₐ[c] E₁)).toMulEquiv.isField hF

end ConstantTensorIsField
end G
end PadicSections
