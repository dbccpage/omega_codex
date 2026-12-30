import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.GaussFieldLattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LatticeLemma.Main

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

def latticeFactorizationGaussField : Prop :=
  ∀ (F₁ : Type) [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    (F' : Type) [NormedField F'] [IsUltrametricDist F'] [CompleteSpace F']
    (ι : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)) →+* F')
    (hι : ∀ f : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)),
      ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁)),
    (∀ (y : F') (ε : ℝ), 0 < ε → ∃ a b : polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ)),
      (∃ pa : MvPolynomial (Fin 1) F₁, (a : MvPowerSeries (Fin 1) F₁) = pa) ∧
      (∃ pb : MvPolynomial (Fin 1) F₁, (b : MvPowerSeries (Fin 1) F₁) = pb) ∧
      b ≠ 0 ∧ ‖y - ι a / ι b‖ < ε) →
    ∀ (m : ℕ) (G : Matrix (Fin m) (Fin m) (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))), G.det ≠ 0 →
    ∃ (E : Matrix (Fin m) (Fin m) (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))))
      (P : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField F₁ 1 (fun _ => (1 : ℝ))))),
      IsUnit E.det ∧
      G * P.map (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))).subtype =
        E.map (algebraMap (polyradiusTateAlgebra F₁ 1 (fun _ => (1 : ℝ))) (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))) ∧
      ‖(P.map (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField F₁ 1 (fun _ => (1 : ℝ)))).subtype).det‖ = 1

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
