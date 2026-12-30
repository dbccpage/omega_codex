import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open IsUltrametricDist Filter

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

lemma padicExpRadius_pos : 0 < padicExpRadius p := by
  unfold padicExpRadius
  exact Real.rpow_pos_of_pos (by exact_mod_cast hp.out.pos) _

lemma padicExpRadius_pow : padicExpRadius p ^ (p - 1) = (p : ℝ)⁻¹ := by
  unfold padicExpRadius
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.out.one_le]; simp
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hq,
    div_mul_cancel₀ _ (by linarith : (p : ℝ) - 1 ≠ 0), Real.rpow_neg_one]

lemma inv_prime_lt_one₃ : (p : ℝ)⁻¹ < 1 := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  exact inv_lt_one_of_one_lt₀ h1

lemma padicExpRadius_le_one : padicExpRadius p ≤ 1 := by
  by_contra h
  push Not at h
  have h2 : 1 ≤ padicExpRadius p ^ (p - 1) := one_le_pow₀ h.le
  rw [padicExpRadius_pow] at h2
  exact absurd h2 (not_le.mpr inv_prime_lt_one₃)

lemma inv_p_le_expConvergenceRadius : (p : ℝ)⁻¹ ≤ padicExpRadius p := by
  rw [← padicExpRadius_pow]
  exact pow_le_of_le_one padicExpRadius_pos.le padicExpRadius_le_one (by have := hp.out.two_le; omega)

lemma pow_prime_eq_pow_pred_mul {M : Type*} [Monoid M] (a : M) : a ^ p = a ^ (p - 1) * a := by
  rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]

lemma padicExpRadius_pow_p : padicExpRadius p ^ p = padicExpRadius p / p := by
  rw [pow_prime_eq_pow_pred_mul (p := p) (padicExpRadius p), padicExpRadius_pow, div_eq_mul_inv, mul_comm]

section Norms

variable {L : Type*} [NormedField L]

lemma norm_prime_of_extendsPadicNorm (hL : extendsPadicNorm L p) : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
  rw [hL p, padicNorm.padicNorm_p_of_prime]; push_cast; rfl

lemma norm_natCast_le_one_of_extendsPadicNorm (hL : extendsPadicNorm L p) (n : ℕ) : ‖(n : L)‖ ≤ 1 := by
  rw [hL n]; exact_mod_cast padicNorm.of_nat n

lemma norm_nat_coprime (hL : extendsPadicNorm L p) {m : ℕ} (hm : ¬ p ∣ m) :
    ‖(m : L)‖ = 1 := by
  rw [hL m, (padicNorm.nat_eq_one_iff m).mpr hm]; simp

lemma norm_factorial (hL : extendsPadicNorm L p) (n : ℕ) :
    padicExpRadius p ^ (n - 1) ≤ ‖(n.factorial : L)‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hdec := Nat.ordProj_mul_ordCompl_eq_self n.factorial p
  have hnd := Nat.not_dvd_ordCompl hp.out hne
  have hv : n.factorial.factorization p = padicValNat p n.factorial :=
    Nat.factorization_def _ hp.out
  have hlt := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn.ne'
  have hnorm : ‖(n.factorial : L)‖ = ((p : ℝ)⁻¹) ^ (padicValNat p n.factorial) := by
    conv_lhs => rw [← hdec]
    push_cast
    rw [norm_mul, norm_pow, norm_prime_of_extendsPadicNorm hL, norm_nat_coprime hL hnd, mul_one, hv]
  rw [hnorm, ← padicExpRadius_pow, ← pow_mul]
  exact pow_le_pow_of_le_one padicExpRadius_pos.le padicExpRadius_le_one (by omega)

lemma norm_pow_div_factorial_le_div_radius_pow_pred (hL : extendsPadicNorm L p) (y : L) (n : ℕ) :
    ‖y ^ n / (n.factorial : L)‖ ≤ ‖y‖ ^ n / padicExpRadius p ^ (n - 1) := by
  rw [norm_div, norm_pow]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos padicExpRadius_pos _)
    (norm_factorial hL n)

lemma norm_pow_div_factorial_le_div_radius_pow₂ (hL : extendsPadicNorm L p) (y : L) (n : ℕ) :
    ‖y ^ n / (n.factorial : L)‖ ≤ (‖y‖ / padicExpRadius p) ^ n := by
  refine (norm_pow_div_factorial_le_div_radius_pow_pred hL y n).trans ?_
  rw [div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos padicExpRadius_pos _)
    (pow_le_pow_of_le_one padicExpRadius_pos.le padicExpRadius_le_one (Nat.sub_le n 1))

end Norms

theorem expSecondOrderEstimate_of (L : Type*) [NormedField L] [IsUltrametricDist L] [CompleteSpace L] :
    expSecondOrderEstimate L p := by
  intro _ hL y hy
  have hom := padicExpRadius_pos (p := p)
  have hr0 : 0 ≤ ‖y‖ / padicExpRadius p := by positivity
  have hr1 : ‖y‖ / padicExpRadius p < 1 := (div_lt_one hom).mpr hy
  have hs : Summable (fun n : ℕ => y ^ n / (n.factorial : L)) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    exact squeeze_zero_norm (norm_pow_div_factorial_le_div_radius_pow₂ hL y) (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  refine ⟨hs, ?_⟩
  have hsplit := hs.sum_add_tsum_nat_add 2
  have h2 : normedFieldExpSeries₂ y - 1 - y = ∑' n : ℕ, y ^ (n + 2) / ((n + 2).factorial : L) := by
    unfold normedFieldExpSeries₂
    rw [← hsplit]
    simp [Finset.sum_range_succ]
    ring
  rw [h2]
  apply norm_tsum_le_of_forall_le
  intro n
  refine (norm_pow_div_factorial_le_div_radius_pow_pred hL y (n + 2)).trans ?_
  have hk : n + 2 - 1 = n + 1 := by omega
  rw [hk]
  have hle : (‖y‖ / padicExpRadius p) ^ n ≤ 1 := pow_le_one₀ hr0 hr1.le
  have heq : ‖y‖ ^ (n + 2) / padicExpRadius p ^ (n + 1) = ‖y‖ ^ 2 / padicExpRadius p * (‖y‖ / padicExpRadius p) ^ n := by
    rw [div_pow, div_mul_div_comm, ← pow_add, ← pow_succ', add_comm 2 n]
  rw [heq]
  calc ‖y‖ ^ 2 / padicExpRadius p * (‖y‖ / padicExpRadius p) ^ n ≤ ‖y‖ ^ 2 / padicExpRadius p * 1 :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ‖y‖ ^ 2 / padicExpRadius p := mul_one _

lemma binom_split {L : Type*} [NormedField L] [IsUltrametricDist L]
    (hL : extendsPadicNorm L p) (x : L) (C : ℝ) (hC : 0 ≤ C)
    (hterm : ∀ k, 1 ≤ k → k < p → ‖x‖ ^ k * (p : ℝ)⁻¹ ≤ C) :
    ‖(1 + x) ^ p - 1 - x ^ p‖ ≤ C := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.one_le; omega⟩
  have hexp : (1 + x) ^ p - 1 - x ^ p =
      ∑ k ∈ Finset.range q, x ^ (k + 1) * ((p.choose (k + 1) : ℕ) : L) := by
    rw [add_comm, add_pow, hq, Finset.sum_range_succ, Finset.sum_range_succ']
    simp
    ring
  rw [hexp]
  apply norm_sum_le_of_forall_le_of_nonneg hC
  intro k hk
  rw [Finset.mem_range] at hk
  have hdvd : p ∣ p.choose (k + 1) := hp.out.dvd_choose_self (by omega) (by omega)
  obtain ⟨m, hm⟩ := hdvd
  rw [norm_mul, norm_pow, hm]
  push_cast
  rw [norm_mul, norm_prime_of_extendsPadicNorm hL]
  calc ‖x‖ ^ (k + 1) * ((p : ℝ)⁻¹ * ‖(m : L)‖) ≤ ‖x‖ ^ (k + 1) * ((p : ℝ)⁻¹ * 1) := by
        gcongr
        exact norm_natCast_le_one_of_extendsPadicNorm hL m
    _ = ‖x‖ ^ (k + 1) * (p : ℝ)⁻¹ := by rw [mul_one]
    _ ≤ C := hterm (k + 1) (by omega) (by omega)

theorem onePlusPowLargeBound_of (L : Type*) [NormedField L] [IsUltrametricDist L] :
    onePlusPowLargeBound L p := by
  intro _ hL x hx
  have hom := padicExpRadius_pos (p := p)
  have hx0 : 0 < ‖x‖ := hom.trans hx
  have hip : (p : ℝ)⁻¹ < ‖x‖ := lt_of_le_of_lt inv_p_le_expConvergenceRadius hx
  set C := max (‖x‖ * (p : ℝ)⁻¹) (‖x‖ ^ (p - 1) * (p : ℝ)⁻¹) with hCdef
  have hC : C < ‖x‖ ^ p := by
    apply max_lt
    ·
      rw [pow_prime_eq_pow_pred_mul (p := p) ‖x‖, mul_comm (‖x‖ ^ (p - 1)) ‖x‖]
      apply mul_lt_mul_of_pos_left _ hx0
      rw [← padicExpRadius_pow]
      exact pow_lt_pow_left₀ hx hom.le (by have := hp.out.two_le; omega)
    · rw [pow_prime_eq_pow_pred_mul (p := p) ‖x‖]
      exact mul_lt_mul_of_pos_left hip (pow_pos hx0 _)
  refine lt_of_le_of_lt (binom_split hL x C (le_trans (by positivity) (le_max_left _ _)) ?_) hC
  intro k hk1 hkp
  have hpinv : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  rcases le_or_gt ‖x‖ 1 with h | h
  · exact le_trans (mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_of_le_one hx0.le h hk1) hpinv) (le_max_left _ _)
  · exact le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h.le (by omega)) hpinv) (le_max_right _ _)

theorem onePlusPowSmallBound_of (L : Type*) [NormedField L] [IsUltrametricDist L] :
    onePlusPowSmallBound L p := by
  intro _ hL x hx
  have hom := padicExpRadius_pos (p := p)
  have hx1 : ‖x‖ ≤ 1 := hx.trans padicExpRadius_le_one
  have hsplit : (1 + x) ^ p - 1 = ((1 + x) ^ p - 1 - x ^ p) + x ^ p := by ring
  rw [hsplit, ← padicExpRadius_pow_p]
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · apply binom_split hL x _ (by positivity)
    intro k hk1 _
    rw [pow_prime_eq_pow_pred_mul (p := p) (padicExpRadius p), padicExpRadius_pow, mul_comm _ (padicExpRadius p)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc ‖x‖ ^ k ≤ ‖x‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg x) hx1 hk1
      _ ≤ padicExpRadius p := hx
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx p

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
