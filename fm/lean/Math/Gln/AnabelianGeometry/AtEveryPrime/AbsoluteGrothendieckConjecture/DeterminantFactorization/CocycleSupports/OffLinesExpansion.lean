import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.OffLinesExpansion
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements

namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ev_grp_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h m : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1)
    (z : Fin h → ℤ_[p]) : ev p ξ (grp p z) = levelMonomial ξ (fun i => PadicInt.toZModPow m (z i)) :=
  ((hEV h).2.2 m ξ hξ).2.1 z

theorem cuspWeightSum_lev_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h n m : ℕ} (x : Fin n → Fin h → ℤ_[p])
    (φ : Fin n → ℂ_[p] → ℂ_[p]) {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1) :
    cuspWeightSum p x φ ξ = ∑ c, φ c (levelMonomial ξ (vectorModPow m x c)) := by
  unfold cuspWeightSum
  simp only [ev_grp_atEveryPrime hEV hξ]
  rfl

end

end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
