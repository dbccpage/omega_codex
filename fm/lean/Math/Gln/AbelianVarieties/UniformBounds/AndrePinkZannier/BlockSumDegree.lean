import Gln.AbelianVarieties.UniformBounds.Part01

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory
open SiegelZilberPink Matrix

theorem P.blockSum_degree_bound : BDG := by
  intro g h M d K τ hτ s hs ⟨L₁, f₁, r₁, m₁⟩ ⟨L₂, f₂, r₂, m₂⟩
  have := f₁
  have := f₂
  have e : ∀ c : LevelCharacteristic (g + h) M, thetaNull₂ M (blk τ s) c =
      thetaNull₂ M τ (c ∘ AbelianUniformBounds.P.MarkedBlockSum.ee finSumFinEquiv ∘ Sum.inl) * thetaNull₂ M s (c ∘ AbelianUniformBounds.P.MarkedBlockSum.ee finSumFinEquiv ∘ Sum.inr) :=
    fun c => AbelianUniformBounds.P.MarkedBlockSum.theta_blockSum finSumFinEquiv hτ hs _
  refine ⟨AbelianUniformBounds.P.MarkedBlockSum.sg finSumFinEquiv hτ hs, L₁ ⊔ L₂, inferInstance,
    (IntermediateField.finrank_sup_le ..).trans (Nat.mul_le_mul r₁ r₂), fun c₀ c => ?_⟩
  rw [ratio, e, e, mul_div_mul_comm]
  exact mul_mem (le_sup_left (a := L₁) (b := L₂) (m₁ _ _)) (le_sup_right (a := L₁) (b := L₂) (m₂ _ _))

end AndrePinkZannierTheory
