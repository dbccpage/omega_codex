import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.FactorizationAtPlace
set_option autoImplicit false
open ArtinGalois.EllipticWhittakerLocal MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SplitLocalKernelBlocks
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem auxiliary_value_ne_zero {G : Glob F k} (Q : QS G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (a₁ a₂ : Q.x.G r) (h : Q.SplitSliceIntegral n r Φ a₁ a₂ ≠ 0) :
    ∃ (bM : QL.InertMiddleCoordinates n r → Q.x.K) (bF bF' : QL.OffBlockIndex n r → Q.x.K),
      Φ ((upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r bM bF)⁻¹ * blockSwapMatrix n r * (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 bF')) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold QS.SplitSliceIntegral
  have : ∀ b : ((QL.InertMiddleCoordinates n r → Q.x.K) × (QL.OffBlockIndex n r → Q.x.K)) × (QL.OffBlockIndex n r → Q.x.K),
      Φ ((upperLeftBlockEmbed n a₁.val * Q.splitLocalYElement n r b.1.1 b.1.2)⁻¹ * blockSwapMatrix n r * (upperLeftBlockEmbed n a₂.val * Q.splitLocalYElement n r 0 b.2)) *
        (starRingEnd ℂ) (Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r b.1.1 b.1.2)) * Q.splitSuperdiagonalCharacter (Q.splitLocalYElement n r 0 b.2) = 0 := by
    intro b; rw [hc]; ring
  simp only [this, integral_zero, mul_zero]
end ArtinGaloisProofs.SplitLocalKernelBlocks
