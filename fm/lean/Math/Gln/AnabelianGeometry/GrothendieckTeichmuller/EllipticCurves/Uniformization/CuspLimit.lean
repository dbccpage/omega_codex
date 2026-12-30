import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Statement
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.LatticeDefs
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology PeriodPair

namespace PadicSections.GrothendieckTeichmullerTheory.R

def InvSqColumnSum (z : ℂ) : ℂ := ∑' n : ℤ, 1 / (z + n) ^ 2

theorem summable_one_div_add_int_sq (z : ℂ) : Summable fun n : ℤ => 1 / (z + n) ^ 2 := by
  have := EisensteinSeries.linear_right_summable z 1 (k := 2) le_rfl
  simpa [zpow_ofNat] using this

theorem invSqColumnSum_neg (z : ℂ) : InvSqColumnSum (-z) = InvSqColumnSum z := by
  unfold InvSqColumnSum
  rw [← (Equiv.neg ℤ).tsum_eq]
  congr with n
  simp only [Equiv.neg_apply, Int.cast_neg]
  congr 1; ring

theorem norm_invSqColumnSum_le_of_half_le_im (z : ℂ) (hz : 1 / 2 ≤ z.im) : ‖InvSqColumnSum z‖ ≤ 8 / z.im ^ 2 := by
  have h0 : 0 < z.im := by linarith
  have h := EisensteinSeries.qExpansion_identity (k := 1) le_rfl ⟨z, h0⟩
  set q := Complex.exp (2 * Real.pi * Complex.I * z) with hq
  have hn : ‖q‖ = Real.exp (-(2 * Real.pi * z.im)) := by
    rw [hq, Complex.norm_exp]; simp
  have hpi := Real.two_le_pi
  set t := 2 * Real.pi * z.im with ht
  have ht1 : 1 ≤ t := by nlinarith
  have he := Real.quadratic_le_exp_of_nonneg (x := t) (by linarith)
  have hm : ‖q‖ * Real.exp t = 1 := by rw [hn, ← Real.exp_add]; simp
  have hq0 := norm_nonneg q
  have h2 : ‖q‖ ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_left he hq0, sq_nonneg t, mul_nonneg hq0 (sq_nonneg t)]
  have h3 : ‖q‖ * t ^ 2 ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left he hq0]
  have hs := tsum_coe_mul_geometric_of_norm_lt_one (r := q) (by linarith)
  have hc : InvSqColumnSum z = (-2 * Real.pi * Complex.I) ^ 2 * (q / (1 - q) ^ 2) := by
    rw [← hs]
    simpa [InvSqColumnSum, hq] using h
  have h4 : 1 / 2 ≤ ‖1 - q‖ := by
    have := norm_sub_norm_le (1 : ℂ) q
    rw [norm_one] at this; linarith
  have h5 : ‖(-2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [hc, norm_mul, norm_div, norm_pow, norm_pow, h5, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have : (2 * Real.pi) ^ 2 * ‖q‖ * z.im ^ 2 = ‖q‖ * t ^ 2 := by rw [ht]; ring
  rw [this]; nlinarith

theorem norm_invSqColumnSum_le_of_half_le_abs_im (z : ℂ) (hz : 1 / 2 ≤ |z.im|) : ‖InvSqColumnSum z‖ ≤ 8 / z.im ^ 2 := by
  rcases le_abs.mp hz with h | h
  · exact norm_invSqColumnSum_le_of_half_le_im z h
  · have := norm_invSqColumnSum_le_of_half_le_im (-z) (by simpa using h)
    rw [invSqColumnSum_neg] at this
    simpa using this

theorem norm_invSqColumnSum_mul_add_le_mul_inv_im (τ : ℍ) (x a : ℝ) (hx : 1 / 2 ≤ |x|) (hτ : 1 ≤ τ.im) :
    ‖InvSqColumnSum (τ * x + a)‖ ≤ 8 / x ^ 2 * (τ.im)⁻¹ := by
  have him : ((τ : ℂ) * x + a).im = τ.im * x := by simp
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hx2 : 0 < x ^ 2 := by positivity
  have := norm_invSqColumnSum_le_of_half_le_abs_im (τ * x + a) (by
    rw [him, abs_mul, abs_of_pos τ.im_pos]; nlinarith)
  refine this.trans ?_
  rw [him, ← div_eq_mul_inv, div_div, mul_pow]
  apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hx2 τ.im_pos)
  nlinarith [mul_nonneg (mul_pos hx2 τ.im_pos).le (sub_nonneg.2 hτ)]

theorem norm_invSqColumnSum_mul_add_le (τ : ℍ) (x a : ℝ) (hx : 1 / 2 ≤ |x|) (hτ : 1 ≤ τ.im) :
    ‖InvSqColumnSum (τ * x + a)‖ ≤ 8 / x ^ 2 :=
  (norm_invSqColumnSum_mul_add_le_mul_inv_im τ x a hx hτ).trans
    (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hτ))

theorem tendsto_invSqColumnSum_zero (s : ℕ → ℍ) (him : Tendsto (fun n => (s n).im) atTop atTop) (x a : ℝ)
    (hx : 1 / 2 ≤ |x|) : Tendsto (fun n => InvSqColumnSum (s n * x + a)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n => 8 / x ^ 2 * ((s n).im)⁻¹) ?_ ?_
  · filter_upwards [him.eventually_ge_atTop 1] with n hn using norm_invSqColumnSum_mul_add_le_mul_inv_im _ x a hx hn
  · simpa using (tendsto_inv_atTop_zero.comp him).const_mul (8 / x ^ 2)

theorem invSqColumnSum_half_ne_zero : InvSqColumnSum ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
  have h : ∀ n : ℤ, 1 / (((1 / 2 : ℝ) : ℂ) + n) ^ 2 = ((1 / (1 / 2 + n) ^ 2 : ℝ) : ℂ) := by
    intro n; push_cast; rfl
  have hs := summable_one_div_add_int_sq ((1 / 2 : ℝ) : ℂ)
  unfold InvSqColumnSum
  simp_rw [h] at hs ⊢
  rw [← Complex.ofReal_tsum, Complex.ofReal_ne_zero]
  rw [Complex.summable_ofReal] at hs
  exact (hs.tsum_pos (fun n => by positivity) 0 (by norm_num)).ne'

theorem hasSum_invSqColumnSum_wp (τ : ℍ) (v : V) : HasSum (fun m : ℤ =>
    (InvSqColumnSum (τ * ((m - v 0 / 2 : ℝ) : ℂ) + (((1 - v 1) / 2 : ℝ) : ℂ)) - InvSqColumnSum (τ * m)) / 4)
    (wp τ v) := by
  set F : ℤ × ℤ → ℂ := fun p =>
    1 / (zz τ v - 1 - 2 * (τ * p.1 + p.2)) ^ 2 - 1 / (2 * ((τ : ℂ) * p.1 + p.2)) ^ 2 with hF
  have hs : Summable F := by
    have h := ((DoubledPeriodPair τ).latticeEquivProd.symm.toEquiv.summable_iff).2
      ((DoubledPeriodPair τ).hasSum_weierstrassP (zz τ v - 1)).summable
    refine h.congr fun p => ?_
    have : (((DoubledPeriodPair τ).latticeEquivProd.symm.toEquiv p).1 : ℂ) = 2 * ((τ : ℂ) * p.1 + p.2) := by
      refine ((DoubledPeriodPair τ).latticeEquiv_symm_apply p).trans ?_
      rw [Lt_ω₁, Lt_ω₂]; ring
    simp only [Function.comp_apply, this, hF]
  have he : wp τ v = ∑' p, F p := by
    rw [← (finTwoArrowEquiv ℤ).tsum_eq]; rfl
  rw [he]
  refine hs.hasSum.prod_fiberwise fun m => ?_
  have := ((summable_one_div_add_int_sq (τ * ((m - v 0 / 2 : ℝ) : ℂ) + (((1 - v 1) / 2 : ℝ) : ℂ))).hasSum.sub
    (summable_one_div_add_int_sq (τ * m)).hasSum).div_const 4
  refine this.congr_fun fun n => ?_
  simp only [hF, sub_div _ _ (4 : ℂ), div_div]
  congr 2
  · unfold zz; push_cast; ring
  · ring

theorem tendsto_wp_sub_wp_ep_zero (s : ℕ → ℍ) (him : Tendsto (fun n => (s n).im) atTop atTop) (v : V)
    (hv : v 0 = 1) : Tendsto (fun n => wp (s n) v - wp (s n) (ep 0)) atTop
      (𝓝 (-InvSqColumnSum ((1 / 2 : ℝ) : ℂ) / 4)) := by
  set a : ℝ := (1 - v 1) / 2 with ha
  set c := InvSqColumnSum ((1 / 2 : ℝ) : ℂ) with hc
  have he : ∀ τ : ℍ, wp τ v - wp τ (ep 0) = (∑' m : ℤ,
      (InvSqColumnSum (τ * ((m - 1 / 2 : ℝ) : ℂ) + a) - InvSqColumnSum (τ * ((m : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)))) / 4 := by
    intro τ
    rw [← ((hasSum_invSqColumnSum_wp τ v).sub (hasSum_invSqColumnSum_wp τ (ep 0))).tsum_eq, ← tsum_div_const]
    congr with m
    have e0 : ep 0 0 = 0 := rfl
    have e1 : ep 0 1 = 0 := rfl
    rw [hv, e0, e1, zero_div, sub_zero, sub_zero]
    ring
  simp_rw [he]
  refine Tendsto.div_const ?_ 4
  have h1 : ∀ m : ℤ, 1 / 2 ≤ |(m : ℝ) - 1 / 2| := by
    intro m
    rw [le_abs]
    rcases le_or_gt m 0 with h | h
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast h
      right; linarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      left; linarith
  have h2 : ∀ m : ℤ, m ≠ 0 → 1 / 2 ≤ |(m : ℝ)| := by
    intro m hm
    have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    linarith
  have hsum : ∀ b : ℝ, Summable fun m : ℤ => 8 / ((m : ℝ) + b) ^ 2 := by
    intro b
    have := ((Real.summable_one_div_int_add_rpow b 2).2 (by norm_num)).mul_left 8
    refine this.congr fun m => ?_
    rw [Real.rpow_two, sq_abs]; ring
  rw [← tsum_ite_eq (0 : ℤ) (fun _ => -c)]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun m : ℤ => 8 / ((m : ℝ) + -(1 / 2)) ^ 2 + (8 / ((m : ℝ) + 0) ^ 2 +
      if m = 0 then ‖c‖ else 0))
    ((hsum _).add ((hsum _).add (hasSum_ite_eq (0 : ℤ) ‖c‖).summable)) (fun m => ?_) ?_
  · have t1 := tendsto_invSqColumnSum_zero s him _ a (h1 m)
    split_ifs with hm
    · have := t1.sub_const c
      rw [zero_sub] at this
      refine this.congr fun n => ?_
      subst hm
      simp [hc]
    · have := t1.sub (tendsto_invSqColumnSum_zero s him _ (1 / 2) (h2 m hm))
      rwa [sub_zero] at this
  · filter_upwards [him.eventually_ge_atTop 1] with n hn m
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [← sub_eq_add_neg]; exact norm_invSqColumnSum_mul_add_le _ _ a (h1 m) hn
    · split_ifs with hm
      · subst hm; simp [hc]
      · rw [add_zero, add_zero]; exact norm_invSqColumnSum_mul_add_le _ _ _ (h2 m hm) hn

theorem tendsto_lam_wp_one (s : ℕ → ℍ) (hre : ∀ n, |(s n).re| ≤ 1)
    (him : Tendsto (fun n => (s n).im) atTop atTop) :
    Tendsto (fun n => lam wp (s n)) atTop (𝓝 1) := by
  have hne : -InvSqColumnSum ((1 / 2 : ℝ) : ℂ) / 4 ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 invSqColumnSum_half_ne_zero) (by norm_num)
  have := (tendsto_wp_sub_wp_ep_zero s him (ep 2) rfl).div (tendsto_wp_sub_wp_ep_zero s him (ep 1) rfl) hne
  rw [div_self hne] at this
  exact this

end PadicSections.GrothendieckTeichmullerTheory.R
