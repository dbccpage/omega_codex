import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.JacobiTheta.Defs

open Complex
open scoped Real
noncomputable section
namespace MumfordTateTateForms.LG
variable {a u v τ : ℂ} {k : ℕ}

theorem thetaTerm_eq_exp_mul_jacobiTheta_term (a u τ : ℂ) (n : ℤ) :
    jt a u τ n = cexp (2 * π * I * a * u + π * I * a ^ 2 * τ) * jacobiTheta₂_term n (u + a * τ) τ := by
  rw [jt, jacobiTheta₂_term, ← Complex.exp_add]; congr 1; ring

def ThetaTermSummableBound (a : ℂ) (k : ℕ) (R S T : ℝ) (n : ℤ) : ℝ :=
  Real.exp R * (4 * π) ^ k * ((|n| ^ k : ℝ) * Real.exp (-π * (T * n ^ 2 - 2 * S * |n|)) +
    ‖a‖ ^ k * ((|n| ^ 0 : ℝ) * Real.exp (-π * (T * n ^ 2 - 2 * S * |n|))))

theorem summable_thetaTermSummableBound (a : ℂ) (k : ℕ) (R S : ℝ) {T : ℝ} (hT : 0 < T) :
    Summable (ThetaTermSummableBound a k R S T) :=
  ((summable_pow_mul_jacobiTheta₂_term_bound S hT k).add
    ((summable_pow_mul_jacobiTheta₂_term_bound S hT 0).mul_left (‖a‖ ^ k))).mul_left _

theorem norm_thetaTerm_le_summableBound {R S T : ℝ} (hT : 0 < T) (hS : |(u + a * τ).im| ≤ S) (hτ : T ≤ τ.im)
    (hR : (2 * π * I * a * u + π * I * a ^ 2 * τ).re ≤ R) (n : ℤ) :
    ‖(2 * π * I * (n + a)) ^ k * jt a u τ n‖ ≤ ThetaTermSummableBound a k R S T n := by
  have h1 : ‖jt a u τ n‖ ≤ Real.exp R * Real.exp (-π * (T * n ^ 2 - 2 * S * |n|)) := by
    rw [thetaTerm_eq_exp_mul_jacobiTheta_term, norm_mul, Complex.norm_exp]
    exact mul_le_mul (Real.exp_le_exp.mpr hR) (norm_jacobiTheta₂_term_le hT hS hτ n)
      (norm_nonneg _) (Real.exp_pos _).le
  have e : ‖2 * π * I * ((n : ℂ) + a)‖ ≤ 2 * π * (|(n : ℝ)| + ‖a‖) := by
    have e0 : ‖2 * π * I * ((n : ℂ) + a)‖ = 2 * π * ‖(n : ℂ) + a‖ := by
      simp [abs_of_pos Real.pi_pos]
    rw [e0]
    gcongr
    exact (norm_add_le _ _).trans_eq (by simp)
  have h2 : ‖(2 * π * I * ((n : ℂ) + a)) ^ k‖ ≤ (4 * π) ^ k * (|(n : ℝ)| ^ k + ‖a‖ ^ k) := by
    rw [norm_pow]
    calc ‖2 * π * I * ((n : ℂ) + a)‖ ^ k ≤ (2 * π * (|(n : ℝ)| + ‖a‖)) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) e k
      _ = (2 * π) ^ k * (|(n : ℝ)| + ‖a‖) ^ k := mul_pow _ _ _
      _ ≤ (2 * π) ^ k * (2 ^ (k - 1) * (|(n : ℝ)| ^ k + ‖a‖ ^ k)) := by
          gcongr; exact add_pow_le (abs_nonneg _) (norm_nonneg _) k
      _ ≤ (2 * π) ^ k * (2 ^ k * (|(n : ℝ)| ^ k + ‖a‖ ^ k)) := by
          gcongr <;> first | norm_num | omega
      _ = (4 * π) ^ k * (|(n : ℝ)| ^ k + ‖a‖ ^ k) := by
          rw [← mul_assoc, ← mul_pow]; ring_nf
  rw [norm_mul]
  calc ‖(2 * π * I * ((n : ℂ) + a)) ^ k‖ * ‖jt a u τ n‖
      ≤ (4 * π) ^ k * (|(n : ℝ)| ^ k + ‖a‖ ^ k) *
          (Real.exp R * Real.exp (-π * (T * n ^ 2 - 2 * S * |n|))) :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = ThetaTermSummableBound a k R S T n := by unfold ThetaTermSummableBound; simp only [Int.cast_abs]; ring

def ThetaTermLocalBound (a : ℂ) (k : ℕ) (u₀ τ₀ : ℂ) : ℤ → ℝ :=
  ThetaTermSummableBound a k ((2 * π * I * a * u₀ + π * I * a ^ 2 * τ₀).re + 2 * π * ‖a‖ + π * ‖a‖ ^ 2 * (τ₀.im / 2))
    (|(u₀ + a * τ₀).im| + 1 + ‖a‖ * (τ₀.im / 2)) (τ₀.im / 2)

theorem summable_thetaTermLocalBound (a : ℂ) (k : ℕ) (u₀ τ₀ : ℂ) (h : 0 < τ₀.im) :
    Summable (ThetaTermLocalBound a k u₀ τ₀) :=
  summable_thetaTermSummableBound _ _ _ _ (half_pos h)

theorem norm_thetaTerm_le_localBound (k : ℕ) (a u₀ τ₀ : ℂ) (h : 0 < τ₀.im) {u τ : ℂ} (hu : ‖u - u₀‖ ≤ 1)
    (hτ : ‖τ - τ₀‖ ≤ τ₀.im / 2) (n : ℤ) :
    ‖(2 * π * I * (n + a)) ^ k * jt a u τ n‖ ≤ ThetaTermLocalBound a k u₀ τ₀ n := by
  unfold ThetaTermLocalBound
  refine norm_thetaTerm_le_summableBound (half_pos h) ?_ ?_ ?_ n
  · have e : (u + a * τ).im = (u₀ + a * τ₀).im + ((u - u₀) + a * (τ - τ₀)).im := by
      rw [← add_im]; congr 1; ring
    rw [e]
    have h3 := abs_im_le_norm ((u - u₀) + a * (τ - τ₀))
    have h4 := norm_add_le (u - u₀) (a * (τ - τ₀))
    have h5 := mul_le_mul_of_nonneg_left hτ (norm_nonneg a)
    rw [norm_mul] at h4
    have h6 := abs_add_le (u₀ + a * τ₀).im ((u - u₀) + a * (τ - τ₀)).im
    linarith
  · have h3 := abs_im_le_norm (τ - τ₀)
    rw [sub_im] at h3
    have h4 := (abs_le.mp (h3.trans hτ)).1
    linarith
  · have e : (2 * π * I * a * u + π * I * a ^ 2 * τ).re = (2 * π * I * a * u₀ + π * I * a ^ 2 * τ₀).re +
        (2 * π * I * a * (u - u₀) + π * I * a ^ 2 * (τ - τ₀)).re := by
      rw [← add_re]; congr 1; ring
    rw [e]
    have h3 := re_le_norm (2 * π * I * a * (u - u₀) + π * I * a ^ 2 * (τ - τ₀))
    have h4 := norm_add_le (2 * π * I * a * (u - u₀)) (π * I * a ^ 2 * (τ - τ₀))
    have e1 : ‖2 * π * I * a * (u - u₀)‖ = 2 * π * ‖a‖ * ‖u - u₀‖ := by
      simp [abs_of_pos Real.pi_pos]
    have e2 : ‖π * I * a ^ 2 * (τ - τ₀)‖ = π * ‖a‖ ^ 2 * ‖τ - τ₀‖ := by
      simp [abs_of_pos Real.pi_pos]
    have h5 : 2 * π * ‖a‖ * ‖u - u₀‖ ≤ 2 * π * ‖a‖ := mul_le_of_le_one_right (by positivity) hu
    have h6 : π * ‖a‖ ^ 2 * ‖τ - τ₀‖ ≤ π * ‖a‖ ^ 2 * (τ₀.im / 2) :=
      mul_le_mul_of_nonneg_left hτ (by positivity)
    linarith

theorem summable_norm_thetaDeriv_term (h : 0 < τ.im) : Summable fun n : ℤ => ‖(2 * π * I * (n + a)) ^ k * jt a u τ n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_thetaTerm_le_localBound k a u τ h (by simp) (by rw [sub_self, norm_zero]; exact (half_pos h).le) n)
    (summable_thetaTermLocalBound a k u τ h)

theorem hasDerivAt_thetaDeriv_succ (h : 0 < τ.im) : HasDerivAt (fun u => ThetaCharDeriv k a u τ) (ThetaCharDeriv (k + 1) a u τ) u := by
  have hd (n : ℤ) (w : ℂ) : HasDerivAt (fun w => (2 * π * I * (n + a)) ^ k * jt a w τ n)
      ((2 * π * I * (n + a)) ^ (k + 1) * jt a w τ n) w := by
    have h0 := ((hasDerivAt_id w).const_mul (2 * π * I * ((n : ℂ) + a))).add_const
      (π * I * ((n : ℂ) + a) ^ 2 * τ)
    simp only [id, mul_one] at h0
    have h1 := (h0.cexp).const_mul ((2 * π * I * ((n : ℂ) + a)) ^ k)
    exact h1.congr_deriv (by rw [jt, pow_succ]; ring)
  unfold ThetaCharDeriv
  exact hasDerivAt_tsum_of_isPreconnected (summable_thetaTermLocalBound a (k + 1) u τ h) Metric.isOpen_ball
    (convex_ball u 1).isPreconnected (fun n w _ => hd n w)
    (fun n w hw => norm_thetaTerm_le_localBound (k + 1) a u τ h (mem_ball_iff_norm.mp hw).le
      (by rw [sub_self, norm_zero]; exact (half_pos h).le) n)
    (Metric.mem_ball_self one_pos) (summable_norm_thetaDeriv_term h).of_norm (Metric.mem_ball_self one_pos)

theorem thetaDeriv_heat_equation (h : 0 < τ.im) : HasDerivAt (fun τ => ThetaCharDeriv k a u τ) (ThetaCharDeriv (k + 2) a u τ / (4 * π * I)) τ := by
  have hne : (4 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hd (n : ℤ) (w : ℂ) : HasDerivAt (fun w => (2 * π * I * (n + a)) ^ k * jt a u w n)
      ((2 * π * I * (n + a)) ^ (k + 2) * jt a u w n / (4 * π * I)) w := by
    have h0 := ((hasDerivAt_id w).const_mul (π * I * ((n : ℂ) + a) ^ 2)).const_add
      (2 * π * I * ((n : ℂ) + a) * u)
    simp only [id, mul_one] at h0
    have h1 := (h0.cexp).const_mul ((2 * π * I * ((n : ℂ) + a)) ^ k)
    exact h1.congr_deriv (by rw [jt, eq_div_iff hne]; ring)
  unfold ThetaCharDeriv
  rw [← tsum_div_const]
  exact hasDerivAt_tsum_of_isPreconnected ((summable_thetaTermLocalBound a (k + 2) u τ h).div_const ‖(4 * π * I : ℂ)‖)
    Metric.isOpen_ball (convex_ball τ (τ.im / 2)).isPreconnected (fun n w _ => hd n w)
    (fun n w hw => by
      rw [norm_div]
      gcongr
      exact norm_thetaTerm_le_localBound (k + 2) a u τ h (by simp) (mem_ball_iff_norm.mp hw).le n)
    (Metric.mem_ball_self (half_pos h)) (summable_norm_thetaDeriv_term h).of_norm (Metric.mem_ball_self (half_pos h))

end MumfordTateTateForms.LG
