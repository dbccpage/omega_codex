import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.Lines
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.OffLinesExpansion

namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem ev_push_row_eq_ev_levelMonomial_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h m : ℕ} {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1)
    (v : Fin h → ℤ_[p]) (g : padicIntMvPowerSeries p 1) :
    ev p ξ (push p ![v] g) = ev p ![levelMonomial ξ (fun i => PadicInt.toZModPow m (v i))] g := by
  rw [((hEV h).2.2 m ξ hξ).2.2.1]
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i]
  simp only [Matrix.cons_val_zero]
  exact ev_grp_atEveryPrime hEV hξ v

theorem sum_levelCoeff_eq_constantCoeff_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h m : ℕ} (f : padicIntMvPowerSeries p h) :
    ∑ b : Fin h → ZMod (p ^ m), levelCoeff₂ m f b = constantCoeff f := by
  have h1 : ∀ i, (1 : Fin h → ℂ_[p]) i ^ p ^ m = 1 := fun i => by simp
  have e := ev_eq_sum_levelCoeff_mul_levelMonomial f h1
  rw [(hEV h).1] at e
  have hmo : ∀ b : Fin h → ZMod (p ^ m), levelMonomial (1 : Fin h → ℂ_[p]) b = 1 := fun b => by
    simp [levelMonomial]
  simp only [hmo, mul_one] at e
  apply padicIntToComplexPadic_injective
  rw [e]
  simp only [padicIntToComplexPadic, map_sum]

theorem eq_zero_of_levelCoeff_eq_zero_atEveryPrime (hp2 : 2 ≤ p) (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h : ℕ} (g : padicIntMvPowerSeries p h)
    (hg : ∀ m b, levelCoeff₂ m g b = 0) : g = 0 :=
  (hEV h).2.1 hp2 g fun ξ ⟨m, hξ⟩ => by
    rw [ev_eq_sum_levelCoeff_mul_levelMonomial g hξ]
    simp [hg]

theorem levelCoeff_sum_push_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h n m : ℕ} (x : Fin n → Fin h → ℤ_[p]) (g : Fin n → padicIntMvPowerSeries p 1) :
    levelCoeff₂ m (∑ c, push p ![x c] (g c)) = fun b => ∑ c, ∑ a : Fin 1 → ZMod (p ^ m),
      if a 0 • vectorModPow m x c = b then levelCoeff₂ m (g c) a else 0 := by
  refine levelCoeff_eq_of_ev_eq_sum _ _ fun ξ hξ => ?_
  obtain ⟨E, hE, -, -⟩ := ((hEV h).2.2 m ξ hξ).1
  rw [← hE, map_sum]
  simp only [hE]
  have e1 : ∀ c, ev p ξ (push p ![x c] (g c)) =
      ∑ a, padicIntToComplexPadic p (levelCoeff₂ m (g c) a) * levelMonomial ξ (a 0 • vectorModPow m x c) := fun c => by
    rw [ev_push_row_eq_ev_levelMonomial_atEveryPrime hEV hξ]
    change ev p ![levelMonomial ξ (vectorModPow m x c)] (g c) = _
    rw [ev_eq_sum_levelCoeff_mul_levelMonomial (ξ := ![levelMonomial ξ (vectorModPow m x c)]) (g c)
      (fun i => by rw [Fin.fin_one_eq_zero i]; exact levelCharacter_pow_prime_pow_eq_one hξ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [levelCharacter_fin_one, levelCharacter_pow_val_eq_smul hξ]
  simp only [e1]
  rw [sum_eq_fourier_sum_supported_on_lines]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [padicIntToComplexPadic, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

end

end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
