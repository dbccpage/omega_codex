import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement

namespace AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable (p : ℕ) [Fact p.Prime]

def bareInvariantUnderScaling : Prop := ∀ (d e R : ℕ) (act : OpenInertiaAction p (d + 1 + e)) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (la : Fin (d + 1) → ℂ_[p]),
    (∀ l, la l ≠ 0) → (∀ (σ : padicInertiaSubgroup p) l, σ • la l = la l) →
    Bare p d e R act c up U T → Bare p d e R act (fun l => la l • c l) up U T

end
end AbsoluteGrothendieck.W72.U
