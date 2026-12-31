import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.OperatorLeibniz

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def integralMatrixInvertibleOfDetNormOne : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] (m : ℕ)
    (P : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring F)),
    ‖(P.map (AbsoluteGrothendieck.ultrametricUnitBallSubring F).subtype).det‖ = 1 →
    ∃ Q : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring F), P * Q = 1 ∧ Q * P = 1

def extendedOperatorPreservesSections : Prop :=
  ∀ (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)
    (ρ : Fin g → ℝ) [Fact (∀ i, 0 < ρ i)] (n m : ℕ) (X : gaussPointOperatorData (C' := C') ρ n m)
    (F₁ : Type) [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
    (J : polyradiusTateAlgebra C' g ρ →+* polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (D' : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+ polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
    (hD' : ∀ a b, D' (a * b) = D' a * b + a * D' b)
    (x : Fin n → polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))), (X.e.map J).mulVec x = x →
    ∃ y : Fin n → polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)), (X.e.map J).mulVec y = y ∧
      sliceExtendedOperator X J D' hD' (fun i => algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)))
        (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (x i)) =
      fun i => algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ))) (y i)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
