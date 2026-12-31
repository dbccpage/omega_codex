import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.Statement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PolynomialTranslation

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def translatedLieEval (S : W4Base p Cp G) (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp) :
    MvPolynomial (Fin (S.d + 1) ⊕ Fin S.e) Cp →ₐ[Cp] S.PS :=
  MvPolynomial.aeval fun x => Sum.elim (fun j => C (S.ta j) * X 0 + C (δ j))
    (fun l => X l.succ + C (δ' l)) x

end

def polynomialTranslationInvariance : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp),
      (∀ j, δ j ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S) → (∀ l, δ' l ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S) →
      (∀ j, ‖δ j‖ ≤ ρ) → (∀ l, ‖δ' l‖ ≤ ρ) →
      ∀ P : MvPolynomial (Fin (S.d + 1) ⊕ Fin S.e) Cp,
        (∀ I, P.coeff I ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S) →
        S.gauss (translatedLieEval S δ δ' P) = S.gauss (translatedLieEval S 0 0 P)

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PolynomialTranslation
