import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Defs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup

structure IharaIsomorphism : Prop where
  nonempty : Nonempty (algebraicClosure ℚ ℂ →+* AlgebraicClosure ℚ)
  galoisGroup : ∀ θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure ℚ,
    ∃ (GT : Subgroup (Out Tripod)) (ι : AnabelianReciprocityLaw.GaloisGroup ℚ ≃ₜ* GT),
      GT = grothendieckTeichmuller ∧ ∀ σ t, IharaValue θ σ t ↔ ι σ = t
  projection : ∀ (g n : ℕ) (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure ℚ), 2 < 2 * g + n →
    ∃ (L : Subgroup (Out (ProSurface g n) × AnabelianReciprocityLaw.GaloisGroup ℚ)) (𝒢 : Subgroup (Out (ProSurface g n)))
      (p : L ≃ₜ* 𝒢), L = lGroup g n θ ∧ 𝒢 = admissible g n ∧ ∀ x, (p x).val = x.val.fst

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
