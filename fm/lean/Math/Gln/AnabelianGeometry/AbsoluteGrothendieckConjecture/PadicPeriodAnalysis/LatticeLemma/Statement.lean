import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Lat

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

def tateLatticeLemma : Prop :=
  ∀ (F₁ : Type) [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    (F' : Type) [NormedField F'] [IsUltrametricDist F'] [CompleteSpace F']
    (ι : tateAlgebraEqualRadius F₁ 1 1 →+* F'),
    (∀ f : tateAlgebraEqualRadius F₁ 1 1,
      ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁)) →
    (∀ (y : F') (ε : ℝ), 0 < ε → ∃ a b : tateAlgebraEqualRadius F₁ 1 1,
      (∃ pa : MvPolynomial (Fin 1) F₁, (a : MvPowerSeries (Fin 1) F₁) = pa) ∧
      (∃ pb : MvPolynomial (Fin 1) F₁, (b : MvPowerSeries (Fin 1) F₁) = pb) ∧
      b ≠ 0 ∧ ‖y - ι a / ι b‖ < ε) →
    ∀ (m : ℕ) (g : Matrix (Fin m) (Fin m) F'), g.det ≠ 0 →
      ∃ e : Matrix (Fin m) (Fin m) (tateAlgebraEqualRadius F₁ 1 1),
        IsUnit e.det ∧
        (∀ i j, ‖(g⁻¹ * e.map ι) i j‖ ≤ 1) ∧
        ‖(g⁻¹ * e.map ι).det‖ = 1

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Lat
