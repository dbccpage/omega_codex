import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.ThetaOnMatrices
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.DivisionByCoordinates

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime] {d e R m q n : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
  {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)}
  {u : Fin e → padicComplexPowerSeries p (d + 1 + e)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))}

theorem eq_zero_of_sum_smul_add_sum_smul_eq_zero₂_atEveryPrime (hD : TransportRankOne.PowerSeriesDivisionStepAtEveryPrime p) (hp : 2 ≤ p) (hHT : openActionHodgeTateData p d e act c up) (hL : isLogHodgeTateDecomposition p d e c up t u)
    (a : Fin (d + 1) → Matrix (Fin m) (Fin n) (padicComplexPowerSeries p (d + 1 + e)))
    (a' : Fin e → Matrix (Fin m) (Fin n) (padicComplexPowerSeries p (d + 1 + e))) (ha : ∀ k i j, a k i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _)
    (ha' : ∀ k i j, a' k i j ∈ boundedFunctionSubring₂AtEveryPrime hD hp _) (h0 : ∑ j, t j • a j + ∑ l, u l • a' l = 0) (j : Fin (d + 1)) :
    a j = 0 := Matrix.ext fun i k => eq_zero_of_sum_coordinates_mul_eq_zero_atEveryPrime hD hp hHT hL (fun j => a j i k) (fun l => a' l i k)
      (fun _ => ha _ _ _) (fun _ => ha' _ _ _) (by
    have := congrFun (congrFun h0 i) k
    rwa [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply] at this) j

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
