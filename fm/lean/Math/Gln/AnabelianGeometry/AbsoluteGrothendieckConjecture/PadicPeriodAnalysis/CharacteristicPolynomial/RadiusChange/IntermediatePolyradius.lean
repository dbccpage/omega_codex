import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

def intermediatePolyradiusData : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ) (r r' : ℝ), 0 < r' → r' ≤ r →
    ∀ (n m : ℕ) [Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)]
      (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')) (κ : C'),
    (∀ f ∈ tateAlgebraEqualRadius C' g r,
      d f ∈ tateAlgebraEqualRadius C' g r ∧ polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r) →
    ∀ (X : gaussPointOperatorData (C' := C') (fun _ : Fin g => r) n m),
    (∀ f, (X.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) → ‖κ‖ / r' ≤ X.ε0 →
    ∀ (ρ : Fin g → ℝ) [Fact (∀ i, 0 < ρ i)], (∀ i, r' ≤ ρ i ∧ ρ i ≤ r) →
    ∃ Y : gaussPointOperatorData (C' := C') ρ n m, Y.ε0 = X.ε0 ∧
      (∀ i j, (Y.e i j : MvPowerSeries (Fin g) C') = X.e i j) ∧
      (∀ f, (Y.D f : MvPowerSeries (Fin g) C') = MvPowerSeries.C κ * d f) ∧
      (∀ j i, (Y.U (Y.col j) i : MvPowerSeries (Fin g) C') = X.U (X.col j) i)

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
