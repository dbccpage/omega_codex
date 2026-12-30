import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.StableLattice.CayleyHamilton

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def gaussPointEquivariance : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] [CharZero C'] (g : ℕ)
    (ρ : Fin g → ℝ) [Fact (∀ i, 0 < ρ i)] (n m : ℕ) (X : gaussPointOperatorData (C' := C') ρ n m)
    (τ : polyradiusTateAlgebra C' g ρ ≃+* polyradiusTateAlgebra C' g ρ) (τK : tateGaussField C' g ρ ≃+* tateGaussField C' g ρ),
    (∀ f, τK (algebraMap _ _ f) = algebraMap _ _ (τ f)) →
    (∀ y, ‖τK y‖ = ‖y‖) →
    ∀ (R Rinv : (Fin n → polyradiusTateAlgebra C' g ρ) →+ (Fin n → polyradiusTateAlgebra C' g ρ)) (c t : C'),
    ‖c‖ = 1 → ‖t‖ ≤ 1 →
    (∀ w, X.e.mulVec w = w → X.e.mulVec (R w) = R w) →
    (∀ w, X.e.mulVec w = w → X.e.mulVec (Rinv w) = Rinv w) →
    (∀ w, X.e.mulVec w = w → R (Rinv w) = w) →
    (∀ w, X.e.mulVec w = w → Rinv (R w) = w) →
    (∀ f w, X.e.mulVec w = w → R (f • w) = τ f • R w) →
    (∀ w, X.e.mulVec w = w →
      R (X.U w) = tateConst ρ c • (X.U (R w) - tateConst ρ t • R w)) →
    (∀ f, τ (X.D f) = tateConst ρ c * X.D (τ f)) →
    ∀ b A, X.IsStable b A →
      ∀ k, ‖(Matrix.charpoly ((algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) (tateConst ρ c))⁻¹ •
          (A.map Subtype.val).map τK +
          algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) (tateConst ρ t) • 1)).coeff k -
        (A.charpoly.coeff k : tateGaussField C' g ρ)‖ ≤ X.ε0

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
