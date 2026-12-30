import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.CoefficientBounds
set_option autoImplicit false
open Filter Topology Complex
noncomputable section
namespace ArtinGaloisProofs.TowerRankinSelbergBounds

section euler
variable {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ)

def lp (u : ℂ) : ℂ := ∑ i, -Complex.log (1 - α i * (qq i : ℂ) ^ (-u))

def localPowerSumCoeff (n : ℕ) : ℂ := ∑ i, Function.extend (fun j : ℕ => qq i ^ j) (fun j : ℕ => α i ^ j / (j : ℂ)) 0 n

variable {α qq} {ϑ : ℝ}

theorem z_small (hqq : ∀ i, 2 ≤ qq i) (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) (hϑ : 0 < ϑ) (i : Fin J) {u : ℂ}
    (hu : -ϑ / 2 ≤ u.re) : ‖α i * (qq i : ℂ) ^ (-u)‖ ≤ (2 : ℝ) ^ (-ϑ / 2) := by
  have hq : (0 : ℝ) < qq i := by have := hqq i; positivity
  have hq2 : (2 : ℝ) ≤ qq i := by exact_mod_cast hqq i
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by have := hqq i; omega : 0 < qq i)]
  calc ‖α i‖ * (qq i : ℝ) ^ (-u).re ≤ (qq i : ℝ) ^ (-ϑ) * (qq i : ℝ) ^ (ϑ / 2) := by
        refine mul_le_mul (hα i) (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) (by positivity) (by positivity)
        simp; linarith
    _ = (qq i : ℝ) ^ (-ϑ / 2) := by rw [← Real.rpow_add hq]; ring_nf
    _ ≤ (2 : ℝ) ^ (-ϑ / 2) := Real.rpow_le_rpow_of_nonpos (by norm_num) hq2 (by linarith)

theorem rho_lt (hϑ : 0 < ϑ) : (2 : ℝ) ^ (-ϑ / 2) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem lp_exp (hqq : ∀ i, 2 ≤ qq i) (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) (hϑ : 0 < ϑ) {u : ℂ}
    (hu : -ϑ / 2 ≤ u.re) : Complex.exp (lp α qq u) = ∏ i, (1 - α i * (qq i : ℂ) ^ (-u))⁻¹ := by
  unfold lp
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := (z_small hqq hα hϑ i hu).trans_lt (rho_lt hϑ)
  have hne : 1 - α i * (qq i : ℂ) ^ (-u) ≠ 0 := by
    intro h0
    have : α i * (qq i : ℂ) ^ (-u) = 1 := by linear_combination -h0
    rw [this, norm_one] at h; exact lt_irrefl _ h
  rw [Complex.exp_neg, Complex.exp_log hne]

theorem re_pos_of_small {z : ℂ} (h : ‖z‖ < 1) : 0 < (1 - z).re := by
  have := Complex.re_le_norm z
  simp; linarith

theorem lp_diff (hqq : ∀ i, 2 ≤ qq i) (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) (hϑ : 0 < ϑ) :
    DifferentiableOn ℂ (lp α qq) {u : ℂ | -ϑ / 2 < u.re} := by
  intro u hu
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold lp
  refine DifferentiableAt.fun_sum fun i _ => ?_
  have h := (z_small hqq hα hϑ i (le_of_lt hu)).trans_lt (rho_lt hϑ)
  have hq : (qq i : ℂ) ≠ 0 := by have := hqq i; exact_mod_cast (by omega : qq i ≠ 0)
  refine DifferentiableAt.neg (DifferentiableAt.clog ?_ (Or.inl (re_pos_of_small h)))
  exact (differentiableAt_const _).sub ((differentiableAt_const _).mul
    ((differentiableAt_id.neg).const_cpow (Or.inl hq)))

theorem lp_bd (hqq : ∀ i, 2 ≤ qq i) (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) (hϑ : 0 < ϑ) {u : ℂ}
    (hu : -ϑ / 2 ≤ u.re) :
    ‖lp α qq u‖ ≤ J * (((2 : ℝ) ^ (-ϑ / 2)) ^ 2 * (1 - (2 : ℝ) ^ (-ϑ / 2))⁻¹ / 2 + (2 : ℝ) ^ (-ϑ / 2)) := by
  unfold lp
  set ρ := (2 : ℝ) ^ (-ϑ / 2)
  have hρ := rho_lt hϑ
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ (Finset.univ : Finset (Fin J)), ‖-Complex.log (1 - α i * (qq i : ℂ) ^ (-u))‖ ≤
      ρ ^ 2 * (1 - ρ)⁻¹ / 2 + ρ := by
    intro i _
    have hz := z_small hqq hα hϑ i hu
    set z := α i * (qq i : ℂ) ^ (-u)
    have hz' : ‖-z‖ < 1 := by rw [norm_neg]; exact hz.trans_lt hρ
    rw [norm_neg, sub_eq_add_neg]
    refine (Complex.norm_log_one_add_le hz').trans ?_
    rw [norm_neg]
    have h0 := norm_nonneg z
    have h1 : 0 < 1 - ‖z‖ := by linarith
    have h2 : 0 < 1 - ρ := by linarith
    gcongr
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem lp_hasSum (hqq : ∀ i, 2 ≤ qq i) (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) (hϑ : 0 < ϑ) {u : ℂ}
    (hu : -ϑ / 2 ≤ u.re) : HasSum (fun n : ℕ => localPowerSumCoeff α qq n * (n : ℂ) ^ (-u)) (lp α qq u) := by
  unfold lp localPowerSumCoeff
  simp_rw [Finset.sum_mul]
  refine hasSum_sum fun i _ => ?_
  have h := (z_small hqq hα hϑ i hu).trans_lt (rho_lt hϑ)
  have hs := Complex.hasSum_taylorSeries_neg_log h
  have hinj : Function.Injective fun j : ℕ => qq i ^ j := Nat.pow_right_injective (hqq i)
  rw [← hinj.hasSum_iff]
  · convert hs using 1
    funext j
    simp only [Function.comp_apply]
    rw [hinj.extend_apply]
    push_cast
    rw [mul_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    ring
  · intro n hn
    rw [Function.extend_apply' _ _ _ (by simpa using hn)]
    simp

theorem localPowerSumCoeff_eq_zero_of_le_one (hqq : ∀ i, 2 ≤ qq i) (n : ℕ) (hn : n ≤ 1) : localPowerSumCoeff α qq n = 0 := by
  unfold localPowerSumCoeff
  refine Finset.sum_eq_zero fun i _ => ?_
  have hinj : Function.Injective fun j : ℕ => qq i ^ j := Nat.pow_right_injective (hqq i)
  by_cases h : ∃ j, qq i ^ j = n
  · obtain ⟨j, rfl⟩ := h
    rw [hinj.extend_apply]
    have hj : j = 0 := by
      by_contra hj
      have := Nat.one_lt_pow hj (by have := hqq i; omega : 1 < qq i)
      omega
    subst hj; simp
  · rw [Function.extend_apply' _ _ _ (by simpa using h)]; rfl

theorem localPowerSumCoeff_eq_zero_of_not_pow (hqq : ∀ i, 2 ≤ qq i) (n : ℕ) (hn : ∀ i j, qq i ^ j ≠ n) : localPowerSumCoeff α qq n = 0 := by
  unfold localPowerSumCoeff
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Function.extend_apply' _ _ _ (by simpa using hn i)]; rfl

theorem norm_localPowerSumCoeff_le (hqq : ∀ i, 2 ≤ qq i) (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) (hϑ : 0 < ϑ) (n : ℕ) :
    ‖localPowerSumCoeff α qq n‖ ≤ J * n := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rw [localPowerSumCoeff_eq_zero_of_le_one hqq n (by omega), norm_zero]; positivity
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin J)),
      ‖Function.extend (fun j : ℕ => qq i ^ j) (fun j : ℕ => α i ^ j / (j : ℂ)) 0 n‖ ≤ n := by
    intro i _
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hinj : Function.Injective fun j : ℕ => qq i ^ j := Nat.pow_right_injective (hqq i)
    by_cases h : ∃ j, qq i ^ j = n
    · obtain ⟨j, rfl⟩ := h
      rw [hinj.extend_apply]
      have ha1 : ‖α i‖ ≤ 1 := (hα i).trans (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast (by have := hqq i; omega : 1 ≤ qq i)) (by linarith))
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      rw [norm_div, norm_pow]
      refine le_trans (div_le_self (by positivity) ?_) ?_
      · rw [Complex.norm_natCast]; exact_mod_cast hj
      · exact (pow_le_one₀ (norm_nonneg _) ha1).trans (by exact_mod_cast hn1)
    · rw [Function.extend_apply' _ _ _ (by simpa using h)]
      simp only [Pi.zero_apply, norm_zero]; positivity
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  simp
end euler

section angle

theorem near_pi_mul {ψ s : ℝ} (h : |Real.sin ψ| ≤ s) : ∃ j : ℤ, |ψ - j * Real.pi| ≤ Real.pi / 2 * s := by
  set j := round (ψ / Real.pi)
  refine ⟨j, ?_⟩
  set r := ψ - j * Real.pi with hr
  have hpi := Real.pi_pos
  have hr1 : |r| ≤ Real.pi / 2 := by
    have h1 := abs_sub_round (ψ / Real.pi)
    have : r = Real.pi * (ψ / Real.pi - j) := by rw [hr]; field_simp
    rw [this, abs_mul, abs_of_pos hpi]
    nlinarith
  have hs : |Real.sin r| = |Real.sin ψ| := by
    have : ψ = r + j * Real.pi := by rw [hr]; ring
    rw [this, Real.sin_add_int_mul_pi, abs_mul]
    simp
  have hjord : 2 / Real.pi * |r| ≤ |Real.sin r| := by
    rcases le_or_gt 0 r with h0 | h0
    · rw [abs_of_nonneg h0]
      have := Real.mul_le_sin h0 (by rw [abs_of_nonneg h0] at hr1; exact hr1)
      exact this.trans (le_abs_self _)
    · rw [abs_of_neg h0]
      have h2 : -r ≤ Real.pi / 2 := by rw [abs_of_neg h0] at hr1; exact hr1
      have := Real.mul_le_sin (by linarith) h2
      rw [Real.sin_neg] at this
      exact this.trans (neg_le_abs _)
  have : 2 / Real.pi * |r| ≤ s := (hjord.trans (le_of_eq hs)).trans h
  have e : |r| = Real.pi / 2 * (2 / Real.pi * |r|) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem real_angle {R W η : ℂ} (hR : R.im = 0) (he : R = Complex.exp W * (1 + η)) (hη : ‖η‖ ≤ 1 / 2) :
    ∃ j : ℤ, |W.im - j * Real.pi| ≤ Real.pi * ‖η‖ := by
  have hs : |Real.sin W.im| ≤ 2 * ‖η‖ := by
    have h1 : (Complex.exp W * (1 + η)).im = 0 := he ▸ hR
    simp only [Complex.mul_im, Complex.exp_re, Complex.exp_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im] at h1
    have hE := Real.exp_pos W.re
    have h2 : Real.sin W.im * (1 + η.re) + Real.cos W.im * η.im = 0 := by
      have : Real.exp W.re * (Real.sin W.im * (1 + η.re) + Real.cos W.im * η.im) = 0 := by
        linear_combination h1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hE.ne'
      · exact h
    have hre := Complex.abs_re_le_norm η
    have him := Complex.abs_im_le_norm η
    have hc := Real.abs_cos_le_one W.im
    have h3 : |Real.sin W.im| * (1 + η.re) ≤ ‖η‖ := by
      have : Real.sin W.im * (1 + η.re) = -(Real.cos W.im * η.im) := by linarith
      have h4 : |Real.sin W.im| * |1 + η.re| = |Real.cos W.im| * |η.im| := by
        rw [← abs_mul, ← abs_mul, this, abs_neg]
      have hpos : (0 : ℝ) < 1 + η.re := by rw [abs_le] at hre; linarith
      rw [abs_of_pos hpos] at h4
      rw [h4]
      calc |Real.cos W.im| * |η.im| ≤ 1 * ‖η‖ := mul_le_mul hc him (abs_nonneg _) zero_le_one
        _ = ‖η‖ := one_mul _
    have h5 : 1 / 2 ≤ 1 + η.re := by rw [abs_le] at hre; linarith
    have h6 := abs_nonneg (Real.sin W.im)
    nlinarith
  obtain ⟨j, hj⟩ := near_pi_mul hs
  exact ⟨j, hj.trans (le_of_eq (by ring))⟩

end angle

end ArtinGaloisProofs.TowerRankinSelbergBounds
