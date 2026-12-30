import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.TorsionDivision.Statement

namespace AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def invariantDerivationWord {h : ℕ} : List (Fin h) → MvPowerSeries (Fin h) ℂ_[p] → MvPowerSeries (Fin h) ℂ_[p]
  | [] => fun f => f
  | i :: w => fun f => invariantDerivationPadicComplex p i (invariantDerivationWord w f)

def vanishesToOrderAtTorsion {h : ℕ} (k j : ℕ) (f : MvPowerSeries (Fin h) ℂ_[p]) : Prop :=
  ∀ w : List (Fin h), w.length < j → ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z →
    evalCpPowerSeries p z (invariantDerivationWord p w f) = 0

def torsionIdealGen {h : ℕ} (k : ℕ) (m : Fin h) : MvPowerSeries (Fin h) ℂ_[p] :=
  (1 + X m) ^ (p ^ k) - 1

def torsionIdealGenPow {h : ℕ} (k : ℕ) (β : Fin h → ℕ) : MvPowerSeries (Fin h) ℂ_[p] :=
  ∏ m, torsionIdealGen p k m ^ β m

def vanishingOrderIdealDecomp : Prop :=
  ∀ (h k j : ℕ) (f : MvPowerSeries (Fin h) ℂ_[p]),
    f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) → vanishesToOrderAtTorsion p k j f →
    ∃ (ι : Type) (_ : Fintype ι) (β : ι → Fin h → ℕ) (g : ι → MvPowerSeries (Fin h) ℂ_[p]),
      (∀ t, ∑ m, β t m = j) ∧
      (∀ t, g t ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) ∧
        polyradiusGaussNorm (fun _ => torsionPointRadius p k) (g t) ≤
          (p : ℝ) ^ j * polyradiusGaussNorm (fun _ => torsionPointRadius p k) f) ∧
      f = ∑ t, torsionIdealGenPow p k (β t) * g t

def higherOrderTorsionDivision : Prop :=
  ∀ (h k j : ℕ) (f : MvPowerSeries (Fin h) ℂ_[p]),
    f ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) → vanishesToOrderAtTorsion p k j f →
    ∀ w : List (Fin h), w.length = j → ∃ c : (Fin h → ZMod (p ^ k)) → ℂ_[p],
      (∀ a, ‖c a‖ ≤ (p : ℝ) ^ (2 * (h : ℝ) + 2 * j - j * k) *
        polyradiusGaussNorm (fun _ => torsionPointRadius p k) f) ∧
      ∀ z : Fin h → ℂ_[p], isLevelTorsionPoint p k z →
        evalCpPowerSeries p z (invariantDerivationWord p w f) = ∑ a, c a * ∏ m, (1 + z m) ^ (a m).val

end

end AbsoluteGrothendieck.DepthThreeHigherOrderDivision.HigherOrderDivision
