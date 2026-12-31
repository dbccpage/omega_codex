import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.DescriptionsAgree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.EvaluationRules
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.LogarithmOfFactor
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_ev_sub_one_lt_one {h : ℕ} {ξ : Fin h → ℂ_[p]} (hz : ∀ i, ‖ξ i - 1‖ < 1) {c : padicIntMvPowerSeries p h}
    (hc : constantCoeff c = 1) : ‖ev p ξ c - 1‖ < 1 := by
  have e : ev p ξ c - 1 = padicSeriesTaylorCoeff p (fun i => ξ i - 1) (c - 1) 0 := by
    rw [← polydiscEvalRingHom_apply _ hz, map_sub, map_one, polydiscEvalRingHom_apply, ev_eq_taylor_zero]
  rw [e]
  exact tay_lt_one _ hz _ (by simp [hc])

theorem padicLogSeries_one_add_prime_mul (t : ℂ_[p]) :
    padicLogSeries p (1 + p * t) = p * ∑' k : ℕ, (rankOneBaseCp p).ι (scaledLogCoeffInt p k) * t ^ (k + 1) := by
  have hι : ∀ a : ℤ_[p], (rankOneBaseCp p).ι a = algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p]) := fun a => rfl
  unfold padicLogSeries
  rw [← tsum_mul_left]
  congr 1
  funext k
  rw [hι, scaledLogCoeffInt_coe, scaledLogCoeff, add_sub_cancel_left]
  simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_natCast, map_add]
  push_cast
  ring

theorem ev_isIntegralLogarithm_eq (hp : p ≠ 2) {h : ℕ} {c ν : padicIntMvPowerSeries p h} (hc : constantCoeff c = 1) (h1 : IsIntegralLogarithm p c ν)
    {ξ : Fin h → ℂ_[p]} (hξ : Tor p ξ) :
    ev p ξ ν = padicLogSeries p (ev p ξ c) - padicLogSeries p (ev p (ξ ^ p) c) / p := by
  obtain ⟨n, hn⟩ := hξ
  have hcu : IsUnit c := isUnit_iff_constantCoeff.2 (by rw [hc]; exact isUnit_one)
  obtain ⟨ν', h18⟩ := exists_isFrobeniusLog hp c hcu
  rw [isIntegralLogarithm_unique h1 (isIntegralLogarithm_of_isFrobeniusLog hc h18)]
  have hz := tors_norm hn
  have hn' : ∀ i, (ξ ^ p) i ^ p ^ n = 1 := fun i => by
    rw [Pi.pow_apply, ← pow_mul, mul_comm, pow_mul, hn i, one_pow]
  have hzp := tors_norm hn'
  have hzb : (fun i => (1 + (ξ i - 1)) ^ p - 1) = fun i => (ξ ^ p) i - 1 :=
    funext fun i => by simp [Pi.pow_apply]
  have hz' : ∀ i, ‖(1 + (ξ i - 1)) ^ p - 1‖ < 1 := fun i => by
    rw [show (1 + (ξ i - 1)) ^ p - 1 = (ξ ^ p) i - 1 by simp [Pi.pow_apply]]
    exact hzp i
  set a := ev p ξ c with ha_def
  set b := ev p (ξ ^ p) c with hb_def
  have ha : ‖a - 1‖ < 1 := norm_ev_sub_one_lt_one hz hc
  have hb : ‖b - 1‖ < 1 := norm_ev_sub_one_lt_one hzp hc
  have hb0 : b ≠ 0 := ne_zero_of_norm_sub_one_lt_one hb
  have hp0 : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  set t := (a ^ p / b - 1) / p with ht_def
  have ht : a ^ p = b * (1 + p * t) := by
    rw [ht_def]
    field_simp
    ring
  have hta : padicSeriesTaylorCoeff p (fun i => ξ i - 1) c 0 = a := (ev_eq_taylor_zero ξ c).symm
  have htb : padicSeriesTaylorCoeff p (fun i => (1 + (ξ i - 1)) ^ p - 1) c 0 = b := by rw [hzb, ← ev_eq_taylor_zero]
  have key := eval_frobeniusLog_eq_tsum hp h18 (fun i => ξ i - 1) hz hz' t (by rw [hta, htb]; exact ht)
    (by rw [htb]; exact hb0)
  rw [ev_eq_taylor_zero, key]
  have hap := padicLogSeries_zpow ha (p : ℤ)
  rw [zpow_natCast] at hap
  have e1 : 1 + (p : ℂ_[p]) * t = a ^ p * b⁻¹ := by
    rw [ht, mul_comm b, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
  have hlog : padicLogSeries p (1 + p * t) = p * padicLogSeries p a - padicLogSeries p b := by
    rw [e1, LogMul_thm (p := p) _ _ hap.1 (norm_inv_sub_one_lt_one hb), hap.2, rankOneLine_log_inv hb]
    push_cast
    ring
  rw [padicLogSeries_one_add_prime_mul] at hlog
  apply mul_left_cancel₀ hp0
  rw [hlog]
  field_simp

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
