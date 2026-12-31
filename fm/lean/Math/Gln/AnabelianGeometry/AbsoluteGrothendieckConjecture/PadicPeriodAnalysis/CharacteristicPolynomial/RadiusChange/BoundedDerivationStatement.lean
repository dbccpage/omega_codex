import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

def derivationMixedRadiusBound : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ) (r : ℝ), 0 < r →
    ∀ (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')),
    (∀ f ∈ tateAlgebraEqualRadius C' g r,
      d f ∈ tateAlgebraEqualRadius C' g r ∧ polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r) →
    ∀ (ρ : Fin g → ℝ), (∀ i, 0 < ρ i ∧ ρ i ≤ r) →
    ∀ (s : ℝ), 0 < s → (∀ i, s ≤ ρ i) →
    ∀ f ∈ polyradiusTateAlgebra C' g ρ, d f ∈ polyradiusTateAlgebra C' g ρ ∧ polyradiusGaussNorm ρ (d f) ≤ polyradiusGaussNorm ρ f / s

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
