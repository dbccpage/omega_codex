import Gln.ArtinConjecture.GaloisFields.LFunctions.LowerBounds.EulerProductLogBound
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.LowerBoundNearExceptionalZero
open ArtinGalois.AW ArtinGalois.AW.Places

theorem low_line {B : Base} (W : TowerWithFamilies B) (π π' : B.Form) (Lg ε : ℝ) (hL2 : 2 ≤ Lg)
    (hDL : ∀ z : ℂ, 0 < z.re → W.DL π π' z = D (sh (W.dat π) z) (st (W.dat π')))
    (hs1 : ∀ x : ℝ, 0 < x → Summable fun p => ‖sh (W.dat π) (x : ℂ) p‖ ^ 2)
    (hs2 : ∀ x : ℝ, 0 < x → Summable fun p => ‖sh (W.dat π') (x : ℂ) p‖ ^ 2)
    (hn1 : ∀ x : ℝ, 1 / Lg ^ 10 ≤ x → nsq (sh (W.dat π) (x : ℂ)) ≤ ε / 4 * Lg)
    (hn2 : ∀ x : ℝ, 1 / Lg ^ 10 ≤ x → nsq (sh (W.dat π') (x : ℂ)) ≤ ε / 4 * Lg) (y : ℝ) :
    1 / Lg ^ 3 * Real.exp (-(ε / 4 * Lg)) ≤ ‖W.DD π π' (((2 / Lg ^ 3 : ℝ) : ℂ) + (y : ℂ) * I)‖ := by
  set u : ℂ := ((2 / Lg ^ 3 : ℝ) : ℂ) + (y : ℂ) * I with hudef
  have hLpos : 0 < Lg := by linarith
  have hL1 : 1 ≤ Lg := by linarith
  have hure : u.re = 2 / Lg ^ 3 := by
    rw [hudef]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  have hu0 : 0 < u.re := by rw [hure]; positivity
  have hx10 : 1 / Lg ^ 10 ≤ u.re / 2 := by
    rw [hure, show 2 / Lg ^ 3 / 2 = 1 / Lg ^ 3 by ring]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ hL1 (by norm_num)
  have hpr := norm_pairing_shift_star_le (W.dat π) (W.dat π') u hu0 (hs1 _ (by positivity)) (hs2 _ (by positivity))
  have h1 := hn1 _ hx10
  have h2 := hn2 _ hx10
  have hD := D_lower (sh (W.dat π) u) (st (W.dat π')) (ε / 4 * Lg) (by linarith)
  rw [← hDL u hu0] at hD
  have hL3 : 2 ≤ Lg ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hL2 3]
  have hinv : 1 / Lg ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  unfold ArtinGalois.AW.TowerWithFamilies.DL at hD
  split_ifs at hD with hpp
  · subst hpp
    set t := ‖u‖ with htdef
    have ht : 2 / Lg ^ 3 ≤ t := by rw [← hure]; exact Complex.re_le_norm u
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
    have hu1 : ‖u + 1‖ ≤ t + 1 := by have := norm_add_le u 1; simpa using this
    rw [norm_div, norm_mul] at hD
    set d := ‖W.DD π π u‖
    set e := Real.exp (-(ε / 4 * Lg))
    have hd0 : 0 ≤ d := norm_nonneg _
    have h1 : e * t ≤ d * ‖u + 1‖ := by rwa [le_div_iff₀ ht0] at hD
    have h2 : t + 1 ≤ Lg ^ 3 * t := by
      have : 2 ≤ Lg ^ 3 * t := by
        have := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ Lg ^ 3)
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      nlinarith
    have h3 : e * t ≤ d * Lg ^ 3 * t := by nlinarith
    have h4 : e ≤ d * Lg ^ 3 := le_of_mul_le_mul_right h3 ht0
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  · calc 1 / Lg ^ 3 * Real.exp (-(ε / 4 * Lg)) ≤ 1 * Real.exp (-(ε / 4 * Lg)) :=
          mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
      _ ≤ _ := by rw [one_mul]; exact hD

end ArtinGaloisProofs.LowerBoundNearExceptionalZero
