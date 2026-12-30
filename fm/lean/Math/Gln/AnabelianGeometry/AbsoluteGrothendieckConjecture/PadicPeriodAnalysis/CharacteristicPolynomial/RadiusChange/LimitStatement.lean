import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def charpolyCoeffLimit : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ) (S : Set ℝ) (ε0 e1 : ℝ),
    (∀ r ∈ S, 0 < r ∧ r < 1) → (∀ η : ℝ, η < 1 → ∃ r ∈ S, η < r) → 0 ≤ ε0 → ε0 < e1 → e1 ≤ 1 →
    ∀ q : ℝ → MvPowerSeries (Fin g) C',
    (∀ r ∈ S, q r ∈ tateAlgebraEqualRadius C' g r ∧ polyradiusGaussNorm (fun _ : Fin g => r) (q r) ≤ 1) →
    (∀ r ∈ S, ∀ r' ∈ S, r' ≤ r → polyradiusGaussNorm (fun _ : Fin g => r') (q r - q r') ≤ ε0) →
    ∃ Q : MvPowerSeries (Fin g) C', (∀ I, ‖coeff I Q‖ ≤ 1) ∧
      ∀ r ∈ S, Q ∈ tateAlgebraEqualRadius C' g r ∧ polyradiusGaussNorm (fun _ : Fin g => r) (Q - q r) ≤ e1

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
