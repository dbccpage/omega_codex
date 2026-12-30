import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules

namespace AbsoluteGrothendieck.SenOperatorRankOne.Inst

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

def kummerCocycleHypotheses : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k → isGammaModuleCocycle p 1 k (kummerCocycle p k)

def KummerCocycleDerivEqNegSmulLog : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (k : ℕ), 1 ≤ k →
    ∀ T : Matrix (Fin 1) (Fin 1) (rankOneBaseCp p).PS, isCocycleSenDeriv p (kummerCocycle p k) T →
      ∀ i j, T i j = (MvPowerSeries.C (-((p : ℂ_[p]) ^ k)⁻¹) : (rankOneBaseCp p).PS) * (multFormalGroupFunctions p hp3).sF

def invariantDerivEigenEqZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (r : ℝ) (μ : ℂ_[p]), 0 < r → 1 < ‖μ‖ → 1 ≤ ‖μ‖ * r →
    ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r,
      (multFormalGroupFunctions p hp3).ds f = (MvPowerSeries.C μ : (rankOneBaseCp p).PS) * f → f = 0

def latticeNormLeOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∀ y ∈ leafClassLattice (rankOneBaseCp p), ‖y‖ ≤ 1

end

end AbsoluteGrothendieck.SenOperatorRankOne.Inst
