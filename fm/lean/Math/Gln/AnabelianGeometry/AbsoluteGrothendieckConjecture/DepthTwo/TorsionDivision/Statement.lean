import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.E

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def invariantDerivationPadicComplex {h : ℕ} (i : Fin h) (f : MvPowerSeries (Fin h) ℂ_[p]) :
    MvPowerSeries (Fin h) ℂ_[p] :=
  (1 + X i) * powerSeriesPartialDeriv i f

def divisionAtTorsionPoints : Prop :=
  ∀ (h k : ℕ) (f : MvPowerSeries (Fin h) ℂ_[p]),
    f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) →
    (∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z → evalCpPowerSeries p z f = 0) →
    ∀ i : Fin h, ∃ c : (Fin h → ZMod (p ^ k)) → ℂ_[p],
      (∀ a, ‖c a‖ ≤ (p : ℝ) ^ ((h : ℝ) + 2 - k) * polyradiusGaussNorm (fun _ => torsionPointRadius p k) f) ∧
      ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z →
        evalCpPowerSeries p z (invariantDerivationPadicComplex p i f) = ∑ a, c a * ∏ m, (1 + z m) ^ (a m).val

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.E
