import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.LevelWeights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.CoefficientHomomorphisms

namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem levelWeightCoefficients_of_weight_rules_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) (hSW : SenWeightRulesAtEveryPrime p) : LevelWeightCoefficientsAtEveryPrime p := by
  intro hp2 h H a ν n hA hν
  have hmem := mem_congruenceSubgroup_iff_isTrivialModPow hA n
  refine ⟨levelCongruenceSubgroup hA n, fun b σ => levelCoeff₂ n (ν σ) b, isOpen_congruenceSubgroup_level hA n, hmem, fun b => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (continuousOn_levelCoeff_atEveryPrime hEV hν.1 n b).mono fun σ hσ => ((hmem σ).1 hσ).1
  · intro σ hσ τ hτ
    exact congrFun (co_hom_atEveryPrime hEV hA hν n hσ hτ) b
  · intro σ _ ξ hξ
    rw [finsum_eq_sum_of_fintype]
    exact ev_eq_sum_levelCoeff_mul_levelMonomial (ν σ) hξ
  · intro w hw ξ hξ δ
    have hS := senWeight_ev_eq_sum_mul_levelCharacter_atEveryPrime hp2 hSW hA.1 w hw hξ
    rw [finsum_eq_sum_of_fintype]
    exact ⟨fun hδ => (hSW hp2).1 _ _ _ hδ hS, fun hδ => by rw [hδ]; exact hS⟩

end

end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
