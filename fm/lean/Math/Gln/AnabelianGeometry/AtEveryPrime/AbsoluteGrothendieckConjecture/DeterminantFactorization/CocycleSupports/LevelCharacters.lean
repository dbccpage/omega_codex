import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.LevelCharacters
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.OffLinesExpansion

namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ev_push_eq_ev_levelMonomial_matrixModPow_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h m : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1)
    (A : Matrix (Fin h) (Fin h) ℤ_[p]) (f : padicIntMvPowerSeries p h) :
    ev p ξ (push p A f) = ev p (fun i => levelMonomial ξ (matrixModPow m A i)) f := by
  rw [((hEV h).2.2 m ξ hξ).2.2.1]
  congr 1
  funext i
  exact ev_grp_atEveryPrime hEV hξ (A i)

theorem levelCoeff_push_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h m : ℕ} (A B : Matrix (Fin h) (Fin h) ℤ_[p]) (hAB : A * B = 1)
    (hBA : B * A = 1) (f : padicIntMvPowerSeries p h) :
    levelCoeff₂ m (push p A f) = fun b => levelCoeff₂ m f (b ᵥ* matrixModPow m B) := by
  have hAB' : matrixModPow m A * matrixModPow m B = 1 := by rw [← matrixModPow_mul, hAB, matrixModPow_one]
  have hBA' : matrixModPow m B * matrixModPow m A = 1 := by rw [← matrixModPow_mul, hBA, matrixModPow_one]
  refine levelCoeff_eq_of_ev_eq_sum _ _ fun ξ hξ => ?_
  rw [ev_push_eq_ev_levelMonomial_matrixModPow_atEveryPrime hEV hξ, ev_eq_sum_levelCoeff_mul_levelMonomial (ξ := fun i => levelMonomial ξ (matrixModPow m A i)) f (fun i => levelCharacter_pow_prime_pow_eq_one hξ _)]
  simp only [levelCharacter_vecMul hξ]
  refine Fintype.sum_equiv (levelVecMulEquiv _ _ hAB' hBA') _ _ fun b => ?_
  show _ = padicIntToComplexPadic p (levelCoeff₂ m f ((b ᵥ* matrixModPow m A) ᵥ* matrixModPow m B)) * _
  rw [Matrix.vecMul_vecMul, hAB', Matrix.vecMul_one]
  rfl

end

end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
