import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.CocycleCoefficients
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.GroupRingStatements

namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ev_add_of_pow_eq_one_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h n : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ n = 1)
    (f g : padicIntMvPowerSeries p h) : ev p ξ (f + g) = ev p ξ f + ev p ξ g := by
  obtain ⟨E, hE, -, -⟩ := ((hEV h).2.2 n ξ hξ).1
  rw [← hE, ← hE, ← hE, map_add]

theorem ev_sub_of_pow_eq_one_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h n : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ n = 1)
    (f g : padicIntMvPowerSeries p h) : ev p ξ (f - g) = ev p ξ f - ev p ξ g := by
  obtain ⟨E, hE, -, -⟩ := ((hEV h).2.2 n ξ hξ).1
  rw [← hE, ← hE, ← hE, map_sub]

theorem ev_push_fix_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h n : ℕ} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {σ : padicInertiaSubgroup p} (hσ : isTrivialModPow p a n σ) (f : padicIntMvPowerSeries p h) {ξ : Fin h → ℂ_[p]}
    (hξ : ∀ i, ξ i ^ p ^ n = 1) : ev p ξ (push p (a σ) f) = ev p ξ f := by
  have hE := (hEV h).2.2 n ξ hξ
  rw [hE.2.2.1]
  congr 1
  funext i
  rw [hE.2.1]
  have hj : ∀ j, ξ j ^ (PadicInt.toZModPow n (a σ i j)).val = if i = j then ξ j else 1 := by
    intro j
    rw [(pow_dvd_sub_iff_toZModPow_eq n _ _).1 (hσ.2 i j), Matrix.one_apply]
    split_ifs
    · rw [map_one, ZMod.val_one_eq_one_mod, pow_mod_of_pow_eq_one₂ (hξ j), pow_one]
    · rw [map_zero, ZMod.val_zero, pow_zero]
  simp only [hj, Finset.prod_ite_eq, Finset.mem_univ, if_true]

theorem levelCoeff_add_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h m : ℕ} (f g : padicIntMvPowerSeries p h) :
    levelCoeff₂ m (f + g) = levelCoeff₂ m f + levelCoeff₂ m g :=
  levelCoeff_eq_of_ev_eq_sum _ _ fun ξ hξ => by
    rw [ev_add_of_pow_eq_one_atEveryPrime hEV hξ, ev_eq_sum_levelCoeff_mul_levelMonomial f hξ, ev_eq_sum_levelCoeff_mul_levelMonomial g hξ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.add_apply, padicIntToComplexPadic, map_add, add_mul]

theorem levelCoeff_sub_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h m : ℕ} (f g : padicIntMvPowerSeries p h) :
    levelCoeff₂ m (f - g) = levelCoeff₂ m f - levelCoeff₂ m g :=
  levelCoeff_eq_of_ev_eq_sum _ _ fun ξ hξ => by
    rw [ev_sub_of_pow_eq_one_atEveryPrime hEV hξ, ev_eq_sum_levelCoeff_mul_levelMonomial f hξ, ev_eq_sum_levelCoeff_mul_levelMonomial g hξ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.sub_apply, padicIntToComplexPadic, map_sub, sub_mul]

end

end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
