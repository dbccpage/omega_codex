import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.Projectors.LineRestriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.Projectors.TorsionPointFibres

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TransportRankOne.Res Matrix
open AbsoluteGrothendieck.L0 (Hol IsHolomorphicOverRadius Tors val ThetaConnection IsEig shift onS es dZ)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField zA)
open AbsoluteGrothendieck.TransportRankOne (iA IsPrimePowerTorsionPoint ConvergesOnOpenPolydisc₂ res)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

noncomputable section
open AbsoluteGrothendieck.W71.Sn
variable {p : ℕ} [Fact p.Prime] {h R f n : ℕ} {CC : Type} [NontriviallyNormedField CC] [CharZero CC]
  (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ)

include hζ in
theorem dL_dotProduct_wL_eq_zero_atEveryPrime {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
    {δ : Fin R → Fin h → ℤ_[p]} {ρ : Fin f → Fin R → padicIntMvPowerSeries p h} {lam : Fin h → ℂ_[p]}
    (H : IsCuspSplittingDataAtEveryPrime p n act N U T δ ρ lam) (k : Fin f) : dL io β ζ δ ⬝ᵥ cuspVectorOnLine io β ζ ρ k = 0 := by
  have := congrArg (pjR io β hζ) (congrFun (congrFun (boundaryRowMatrix_mul_cuspVectorMatrix_atEveryPrime H) ()) k)
  simpa only [Matrix.mul_apply, map_sum, map_mul, lineRestriction_boundaryRowMatrix, lineRestriction_cuspVectorMatrix, Matrix.zero_apply, map_zero, dotProduct] using this

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.IsGradedKernelProjector
