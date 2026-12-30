import Gln.GaussianModel.Corollaries.Basic

noncomputable section

namespace ModelCorollaries.Statement.SatoTateLaw₂

open NumberField IsDedekindDomain Filter Topology Asymptotics Finset Real ComplexConjugate
open GaussianFoundations.Ideles (Place)

variable (E : Type) [Field E] [NumberField E]

theorem finite_upTo (x : ℝ) : (primesNormLe E x).Finite :=
  ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 E) ⌊x⌋₊).preimage HeightOneSpectrum.asIdeal_injective.injOn).subset fun _ m => Nat.le_floor m

def primes (x : ℝ) : Finset (Place E) := (finite_upTo E x).toFinset

def theta (x : ℝ) : ℝ := ∑ v ∈ primes E x, log v.asIdeal.absNorm

variable {E} {a b : Place E → ℂ} {m : ℂ} {x : ℝ}

theorem mem_primes {v} : v ∈ primes E x ↔ v.asIdeal.absNorm ≤ x := (finite_upTo E x).mem_toFinset

theorem finsum_upTo (a : Place E → ℂ) (x) : ∑ᶠ v ∈ primesNormLe E x, a v = ∑ v ∈ primes E x, a v := finsum_mem_eq_finite_toFinset_sum ..

theorem hasMean_iff : HasMean a m ↔ Tendsto (fun x => (∑ v ∈ primes E x, a v) / #(primes E x)) atTop (𝓝 m) :=
  tendsto_congr fun x => by rw [finsum_upTo, Set.ncard_eq_toFinset_card _ (finite_upTo E x)]; rfl

theorem tendsto_primes : Tendsto (primes E) atTop atTop :=
  tendsto_atTop_finset_of_monotone (fun _ _ l _ h => mem_primes.2 ((mem_primes.1 h).trans l)) fun _ => ⟨_, mem_primes.2 le_rfl⟩

theorem two_le (v : Place E) : (2 : ℝ) ≤ v.asIdeal.absNorm := mod_cast GaussianFoundations.Ideles.one_lt_pnorm v

theorem log_le {v} (h : v ∈ primes E x) : log v.asIdeal.absNorm ≤ log x := log_le_log (two_pos.trans_le (two_le v)) (mem_primes.1 h)

theorem exists_limit (e : ∀ᶠ v in cofinite, a v = b v) : ∃ c, Tendsto (fun x => ∑ v ∈ primes E x, b v - ∑ v ∈ primes E x, a v) atTop (𝓝 c) := by
  have : Summable fun v => b v - a v := summable_zero.congr_cofinite (e.mono fun v e => by simp [e])
  exact ⟨_, (Tendsto.comp this.hasSum tendsto_primes).congr fun _ => sum_sub_distrib ..⟩

theorem mean_congr (h : HasMean a m) (e : ∀ᶠ v in cofinite, a v = b v) : HasMean b m := by
  obtain ⟨c, t⟩ := exists_limit e
  have large := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).comp (tendsto_card_atTop_atTop.comp (tendsto_primes (E := E)))
  rw [hasMean_iff] at h ⊢
  convert h.add (t.mul large) using 2
  · simp only [Function.comp]; ring
  · simp

theorem sharp_congr (h : HasSharpMean a m) (e : ∀ᶠ v in cofinite, a v = b v) : HasSharpMean b m := by
  obtain ⟨c, t⟩ := exists_limit (e.mono fun v => congrArg (· * (log v.asIdeal.absNorm : ℂ)))
  have large : Tendsto (fun x => ‖√x * log x ^ 2‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp (tendsto_sqrt_atTop.atTop_mul_atTop₀ ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop))
  refine (IsBigO.add h ((t.isBigO_one ℝ).trans ((isLittleO_one_left_iff ℝ).2 large).isBigO)).congr_left fun x => ?_
  simp only [finsum_upTo]; ring

theorem sharp_conj (h : HasSharpMean a m) : HasSharpMean (fun v => conj (a v)) (conj m) :=
  (isBigO_of_le _ fun x => by rw [← Complex.norm_conj]; simp only [finsum_upTo, map_sub, map_sum, map_mul, Complex.conj_conj, Complex.conj_ofReal]; rfl).trans h

theorem tendsto_weighted (h : HasSharpMean a m) : Tendsto (fun x : ℝ => (∑ v ∈ primes E x, a v * log v.asIdeal.absNorm) / x) atTop (𝓝 m) := by
  have small : (fun x => √x * log x ^ 2) =o[atTop] fun x : ℝ => (x : ℂ) := Complex.isLittleO_ofReal_right.2 <|
    ((isBigO_refl (√·) atTop).mul_isLittleO (isLittleO_log_rpow_rpow_atTop 2 one_half_pos)).congr' (by simp)
      ((eventually_ge_atTop 0).mono fun x l => by simp only [← sqrt_eq_rpow, mul_self_sqrt l])
  refine (zero_add m ▸ (IsBigO.trans_isLittleO h small).tendsto_div_nhds_zero.add_const m).congr' ((eventually_ne_atTop 0).mono fun x ne => ?_)
  have : (x : ℂ) ≠ 0 := mod_cast ne
  simp only [finsum_upTo]; field_simp; ring

theorem card_le (one : 1 ≤ x) {c : ℝ} (pos : 0 < c) : c * (#(primes E x) * log x) ≤ theta E x + c * log x / log 2 * theta E (x ^ c) := by
  classical
  have log_pos := log_nonneg one
  have two := Real.log_pos one_lt_two
  have term v : c * log x ≤ log (v : Place E).asIdeal.absNorm + c * log x / log 2 * if v ∈ primes E (x ^ c) then log v.asIdeal.absNorm else 0 := by
    split_ifs with h
    · grw [← two_le v, div_mul_cancel₀ _ two.ne']; linarith
    · rw [mul_zero, add_zero, ← log_rpow (by positivity)]
      exact log_le_log (by positivity) (not_le.1 (mt mem_primes.2 h)).le
  grw [mul_left_comm, ← nsmul_eq_mul, card_nsmul_le_sum _ _ _ fun v _ => term v, sum_add_distrib, ← mul_sum, sum_ite_mem, theta, theta]
  gcongr
  exact inter_subset_right

variable (one : HasSharpMean (E := E) 1 1)
include one

theorem tendsto_theta : Tendsto (fun x => theta E x / x) atTop (𝓝 1) :=
  tendsto_ofReal_iff.1 ((tendsto_weighted one).congr fun x => by simp [theta])

theorem tendsto_card : Tendsto (fun x => #(primes E x) * log x / x) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun b l => ?_, fun b l => ?_⟩
  · filter_upwards [(tendsto_theta one).eventually_const_lt l, eventually_gt_atTop 0] with x h pos
    exact h.trans_le (by grw [theta, sum_le_card_nsmul _ _ _ fun _ => log_le, nsmul_eq_mul])
  obtain ⟨c, above, below⟩ := exists_between (inv_lt_one_of_one_lt₀ l)
  have pos : 0 < c := lt_trans (by positivity) above
  have t := (tendsto_theta one).add ((((tendsto_theta one).comp (tendsto_rpow_atTop pos)).mul
    (isLittleO_log_rpow_atTop (sub_pos.2 below)).tendsto_div_nhds_zero).mul_const (c / log 2))
  filter_upwards [t.eventually_lt_const (u := c * b) (by simpa using (inv_lt_iff_one_lt_mul₀ (by positivity)).1 above), eventually_ge_atTop 1] with x h large
  refine lt_of_mul_lt_mul_left (lt_of_le_of_lt ?_ h) pos.le
  grw [← mul_div_assoc, card_le large pos, Function.comp, rpow_sub (by positivity), rpow_one]
  exact le_of_eq (by field_simp)

theorem hasMean_of_sharp (h : HasSharpMean a m) {B} (le : ∀ v, ‖a v‖ ≤ B) : HasMean a m := by
  have : Tendsto (fun x : ℝ => (∑ v ∈ primes E x, a v * log x) / x) atTop (𝓝 m) := by
    refine (tendsto_weighted h).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_gt_atTop 0).mono fun x pos => ?_)
      (by simpa only [sub_self, mul_zero] using ((tendsto_card one).sub (tendsto_theta one)).const_mul B))
    rw [dist_eq_norm', ← sub_div, ← sub_div, norm_div, Complex.norm_of_nonneg pos.le, ← mul_div_assoc, theta, ← nsmul_eq_mul, ← sum_const,
      ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    refine div_le_div_of_nonneg_right (norm_sum_le_of_le _ fun v mem => ?_) pos.le
    rw [← mul_sub, ← Complex.ofReal_sub]
    exact norm_mul_le_of_le (le v) (Complex.norm_of_nonneg (sub_nonneg.2 (log_le mem))).le
  have := this.div (tendsto_card one).ofReal (by simp)
  rw [Complex.ofReal_one, div_one] at this
  refine hasMean_iff.2 (this.congr' ((eventually_gt_atTop 1).mono fun x l => ?_))
  have : (log x : ℂ) / x ≠ 0 := mod_cast (div_pos (log_pos l) (one_pos.trans l)).ne'
  simp only [Pi.div_apply, ← sum_mul, mul_div_assoc _ _ x, mul_div_assoc _ _ (x : ℂ)]
  push_cast
  exact mul_div_mul_right _ _ this

end ModelCorollaries.Statement.SatoTateLaw₂
