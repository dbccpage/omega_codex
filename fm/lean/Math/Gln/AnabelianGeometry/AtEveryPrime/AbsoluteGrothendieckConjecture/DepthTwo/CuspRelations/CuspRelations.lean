import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.CuspRelations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.GaussNormBound

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries Matrix Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem oneSubSenMatrix_mem_tateAlgebra_atEveryPrime (hp2 : 2 ≤ p) {h R : ℕ} (k : ℕ)
    (Th : Fin R × (Fin h →₀ ℕ) → Fin R × (Fin h →₀ ℕ) → ℂ_[p]) (hM : isNullColMatrix Th) (i j : Fin R) :
    oneSubSenMatrix p (sharpRootEpsilonSubOneAtEveryPrime p hp2 k) Th i j ∈ tateAlgebraEqualRadius ℂ_[p] h (torsionPointRadius p k) := by
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hT := (senMatrix_mem_tateAlgebra_gaussNorm_le_atEveryPrime p hp3 k Th hM i j).1
  unfold oneSubSenMatrix
  rw [Matrix.sub_apply, Matrix.one_apply]
  split_ifs
  · exact (tateAlgebraEqualRadius ℂ_[p] h _).sub_mem (tateAlgebraEqualRadius ℂ_[p] h _).one_mem hT
  · exact (tateAlgebraEqualRadius ℂ_[p] h _).sub_mem (tateAlgebraEqualRadius ℂ_[p] h _).zero_mem hT

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
