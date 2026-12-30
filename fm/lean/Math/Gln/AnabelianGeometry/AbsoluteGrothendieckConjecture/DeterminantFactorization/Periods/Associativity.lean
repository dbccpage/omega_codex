import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Factorization.PrincipalUnitLogarithms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.CommutesWithSubstitution
namespace AbsoluteGrothendieck.DeterminantFactorization.PeriodAssociativity
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ascent_from_finite_index_subgroup : FourthAuxiliaryStatement p := by
  have hGR : GroupElementLinearTermRules p := IntegralLogarithm₃.groupElementLinearTermRules_holds
  have hPU : GroupRingSubstitutionRules p := IntegralLogarithm₃.substitution_rules_holds
  have mul : ∀ {c ν c' ν' : padicIntMvPowerSeries p 3}, TelescopingFactorization.isOrderTwoUnitLog c ν → TelescopingFactorization.isOrderTwoUnitLog c' ν' → TelescopingFactorization.isOrderTwoUnitLog (c * c') (ν + ν') := fun h1 h2 =>
    ⟨by rw [map_mul, h1.1, h2.1, mul_one], by rw [(hGR 3).2.2.2.2.1, h1.2.1, h2.2.1]; simp,
      IntegralLogarithm₃.isIntegralLogarithm_mul h1.1 h2.1 h1.2.2 h2.2.2⟩
  have psh : ∀ {j : ℕ} (y : Fin j → Fin 3 → ℤ_[p]) {c ν : padicIntMvPowerSeries p j}, TelescopingFactorization.isOrderTwoUnitLog c ν →
      TelescopingFactorization.isOrderTwoUnitLog (push p y c) (push p y ν) := fun y _ _ h1 =>
    ⟨by rw [TelescopingFactorization.constantCoeff_push_of_rules hPU, h1.1], by rw [TelescopingFactorization.lin_push_of_rules hPU, h1.2.1]; simp, IntegralLogarithm₃.isIntegralLogarithm_push y h1.1 h1.2.2⟩
  have eq : ∀ {c ν c' ν' : padicIntMvPowerSeries p 3}, TelescopingFactorization.isOrderTwoUnitLog c ν → TelescopingFactorization.isOrderTwoUnitLog c' ν' → ν = ν' → c = c' := fun h1 h2 e =>
    IntegralLogarithm₃.isIntegralLogarithm_injective h1.1 h2.1 (h1.2.1.trans h2.2.1.symm) h1.2.2 (e ▸ h2.2.2)
  intro ν J O _ hJ hO hJO
  have uJ : TelescopingFactorization.isOrderTwoUnitLog J _ := ⟨((TelescopingFactorization.two_le_order_sub_one_iff hGR).1 hJ).1, ((TelescopingFactorization.two_le_order_sub_one_iff hGR).1 hJ).2, hJO.1⟩
  have uO : TelescopingFactorization.isOrderTwoUnitLog O _ := ⟨((TelescopingFactorization.two_le_order_sub_one_iff hGR).1 hO).1, ((TelescopingFactorization.two_le_order_sub_one_iff hGR).1 hO).2, hJO.2⟩
  refine eq (mul (mul (psh _ uJ) (psh _ uJ)) (psh _ uO)) (mul (mul (psh _ uJ) (psh _ uJ)) (psh _ uO)) ?_
  simp only [TelescopingFactorization.push_pair_three_term_sum hPU, TelescopingFactorization.push_add_push_neg_one hPU]
  have e1 : (![1, 0, 0] + ![0, 1, 0] : Fin 3 → ℤ_[p]) = ![1, 1, 0] := by
    funext i; fin_cases i <;> simp
  have e2 : (![1, 1, 0] + ![0, 0, 1] : Fin 3 → ℤ_[p]) = ![1, 1, 1] := by
    funext i; fin_cases i <;> simp
  have e3 : (![0, 1, 0] + ![0, 0, 1] : Fin 3 → ℤ_[p]) = ![0, 1, 1] := by
    funext i; fin_cases i <;> simp
  have e4 : (![1, 0, 0] + ![0, 1, 1] : Fin 3 → ℤ_[p]) = ![1, 1, 1] := by
    funext i; fin_cases i <;> simp
  rw [e1, e2, e3, e4]
  abel

end
end AbsoluteGrothendieck.DeterminantFactorization.PeriodAssociativity
