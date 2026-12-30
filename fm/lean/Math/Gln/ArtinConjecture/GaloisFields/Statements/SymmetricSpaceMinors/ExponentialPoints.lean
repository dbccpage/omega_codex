import Gln.ArtinConjecture.GaloisFields.Statements.SymmetricSpaceMinors.QuadraticConjugation
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGalois.SymmetricSpacePolarPoints
open ArtinGalois.KA

def BoundAtPolarPoints : Prop := ∀ (N : ℕ) (l : Fin N → ℤ) (κ : ℕ), 0 < N → 1 ≤ κ → (∀ i j : Fin N, i < j → (κ : ℤ) ≤ l j - l i) →
  ∀ μ : MeasureTheory.Measure (Matrix.orthogonalGroup (Fin N) ℝ), MeasureTheory.IsProbabilityMeasure μ →
    μ.IsMulRightInvariant →
  ∃ C : ℝ, ∀ (Y : Matrix (Fin N) (Fin N) ℝ), Yᵀ = -Y → ∀ u ∈ Matrix.unitaryGroup (Fin N) ℂ,
    let g : Matrix (Fin N) (Fin N) ℂ := NormedSpace.exp (Complex.I • Y.map (algebraMap ℝ ℂ)) * u
    ‖∫ o, vec l ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * g) ∂μ‖ ≤
      C * entrywiseNorm (g⁻¹ * g.map (starRingEnd ℂ)) ^ (-(κ : ℝ))
end ArtinGalois.SymmetricSpacePolarPoints
