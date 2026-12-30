import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.CocycleRule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.ComponentWeights

namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem cocycleSupportDecomposition_of_homWeight_atEveryPrime (hPU : GroupRingSubstitutionRules p) (hPC : SubstitutionJointContinuity p) (hEV : GroupRingEvaluationRulesAtEveryPrime p) (hSW : SenWeightRulesAtEveryPrime p)
    (hWa : HomWeightExistsUniqueAtEveryPrime p) : CocycleSupportDecompositionAtEveryPrime p := by
  intro hp2 h n H a x ν φ hn hA hx hν hφ1 hW
  obtain ⟨μ, hμ0, hμ⟩ := exists_levelCoeff_sub_coboundary_eq_zero_atEveryPrime hp2 hEV hSW hWa hPU hPC hA hx hν hW
  have hν' : IsAugmentationAddCocycle p H a (fun σ => ν σ - (push p (a σ) μ - μ)) :=
    AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.isAugmentationAddCocycle_sub hPU hν (isAugmentationAddCocycle_coboundary hPU hPC hA μ)
  obtain ⟨νc, hc, hc0, hdec⟩ := exists_cont_line_decomposition_atEveryPrime hp2 hEV hPU hPC hx.1 hn _ hν'.1 hν'.2.1
    (fun σ hσ m y hy => hμ m σ hσ y hy)
  have hcoc := cocycle_components_cocycle_rule_atEveryPrime hp2 hEV hPU hn hx _ νc hν' hc0 hdec
  have hνc : ∀ c, IsAugmentationAddCocycle p H (tw p 1) (νc c) := fun c => ⟨hc c, hc0 c, hcoc c⟩
  have hdec' : ∀ σ ∈ H, ν σ = ∑ e, push p ![x e] (νc e σ) + (push p (a σ) μ - μ) := fun σ hσ => by
    have e := hdec σ hσ
    beta_reduce at e
    rw [← e, sub_add_cancel]
  exact ⟨μ, νc, hμ0, fun e => ⟨hνc e, cocycle_components_hasCocycleWeights_atEveryPrime hp2 hEV hSW hWa hn hA hx hφ1 hW hνc hdec' e⟩, hdec'⟩

end

end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
