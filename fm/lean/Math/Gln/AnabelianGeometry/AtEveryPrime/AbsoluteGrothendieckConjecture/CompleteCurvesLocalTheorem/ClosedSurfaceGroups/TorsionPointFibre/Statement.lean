import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TorsionPointFibre.Statement

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TorsionPointFibre
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (chi dZ)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂ evZ fib)
open AbsoluteGrothendieck.ClosedSurfaceClasses (IsFreeSenModuleWithJetCondition)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def FibreCoordinatesModuloSpanExistAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T δ S lam, IsFreeSenModuleWithJetCondition p d e R act c up U T δ S lam →
    ∀ H0 : Subgroup (padicInertiaSubgroup p), IsOpen (H0 : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H0, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) → (∀ m ∈ S, dZ p δ m = 0) →
    (∀ σ ∈ H0, ∀ m ∈ S, auxiliaryActionDatum p act U σ m ∈ Submodule.span (padicIntMvPowerSeries p (d + 1 + e)) S) →
    ∀ ζ : Fin (d + 1 + e) → ℂ_[p], IsPrimePowerTorsionPoint p ζ →
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (n : ℕ) (π : (Fin R → ℂ_[p]) →ₗ[ℂ_[p]] (Fin n → ℂ_[p])) (w : Fin n → ℕ)
      (dl : Fin n → ℂ_[p]) (y : Fin R → ℂ_[p]), H ≤ H0 ∧
      IsFibreCoordinates p act U ζ (T.map (evZ p ζ)) (dv p δ ζ) (ValueSpanAtPoint p S ζ) H π w dl y

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TorsionPointFibre
