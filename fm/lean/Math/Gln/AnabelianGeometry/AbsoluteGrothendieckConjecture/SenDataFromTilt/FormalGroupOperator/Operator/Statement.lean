import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

def multFormalGroupCoord (p : ℕ) [Fact p.Prime] : (rankOneBaseCp p).PS := (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ_[p])

def binomialSubOneSubX (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) : (rankOneBaseCp p).PS :=
  (padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1 - MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ_[p])

def logEulerDerivBounded : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (r : ℝ), 0 < r → r < 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r,
      (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r ∧
      polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) ((multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds f) ≤
        C * polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r) f

def binomialDiffQuotientLimit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (r : ℝ), 0 < r → r < 1 →
    Tendsto (fun a : ℤ_[p] => polyradiusGaussNorm (fun _ : Fin (rankOneBaseCp p).g => r)
        (MvPowerSeries.C ((rankOneBaseCp p).ι (a - 1))⁻¹ *
          binomialSubOneSubX p a -
          (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds (multFormalGroupCoord p)))
      (𝓝[≠] 1) (𝓝 0)

def leibnizRuleCoord : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (r : ℝ) (H : Subgroup (padicInertiaSubgroup p)) (R : ℕ)
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (v w : Fin R → (rankOneBaseCp p).PS),
    0 < r → r < 1 → hasSenDerivative₂ p hp3 r H U v w →
    hasSenDerivative₂ p hp3 r H U (fun i => multFormalGroupCoord p * v i)
      (fun i => (multFormalGroupFunctions p hp3).sF * (multFormalGroupFunctions p hp3).ds (multFormalGroupCoord p) * v i + multFormalGroupCoord p * w i)

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
