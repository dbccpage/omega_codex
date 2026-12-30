import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.ReImTopology
set_option autoImplicit false
open Complex Metric Real

namespace ArtinGaloisProofs.e_approx

lemma sinh_re' (z : ℂ) : (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im := by
  rw [Complex.sinh, Real.sinh_eq]
  simp [Complex.exp_re, Real.cos_neg]
  ring

lemma norm_phi (F : ℂ → ℂ) (a κ : ℝ) (u : ℂ) :
    ‖F u * Complex.exp (κ * Complex.sinh (π * (u + a) / 4))‖ =
      ‖F u‖ * Real.exp (κ * (Real.sinh (π * (u.re + a) / 4) * Real.cos (π * u.im / 4))) := by
  rw [norm_mul, Complex.norm_exp]
  congr 2
  rw [Complex.re_ofReal_mul, sinh_re']
  congr 3
  · simp
  · simp

theorem two_const {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a M ε κ : ℝ} (ha : 0 < a) (hκ : 0 ≤ κ)
    (hbd : ∀ u : ℂ, -a ≤ u.re → u.re ≤ 3 → |u.im| ≤ 2 → ‖F u‖ ≤ M)
    (hsm : ∀ u : ℂ, u.re = 3 → |u.im| ≤ 2 → ‖F u‖ ≤ ε)
    (hκε : ε * Real.exp (κ * Real.sinh (π * (3 + a) / 4)) ≤ M)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖F (t * I)‖ ≤ M * Real.exp (-(κ * (Real.sinh (π * a / 4) * Real.cos (π / 4)))) := by
  set Φ : ℂ → ℂ := fun u => F u * Complex.exp (κ * Complex.sinh (π * (u + a) / 4)) with hΦ
  have hΦd : Differentiable ℂ Φ := by
    apply hF.mul
    apply Differentiable.cexp
    apply Differentiable.const_mul
    apply Differentiable.csinh
    fun_prop
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbd 0 (by simp; linarith) (by simp) (by simp))
  set U : Set ℂ := Set.Ioo (-a) 3 ×ℂ Set.Ioo (-2) 2 with hU
  have hUb : Bornology.IsBounded U := by
    apply (isBounded_closedBall (x := (0 : ℂ)) (r := 3 + 2 + a)).subset
    intro z hz
    rw [hU, Complex.mem_reProdIm] at hz
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
    rw [mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    have : |z.re| ≤ 3 + a := abs_le.2 ⟨by linarith, by linarith⟩
    have : |z.im| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hfr : ∀ z ∈ frontier U, ‖Φ z‖ ≤ M := by
    intro z hz
    rw [hU, frontier_reProdIm, closure_Ioo (show -a ≠ 3 by linarith), closure_Ioo (show (-2 : ℝ) ≠ 2 by norm_num),
      frontier_Ioo (show -a < 3 by linarith), frontier_Ioo (show (-2 : ℝ) < 2 by norm_num)] at hz
    rw [hΦ, norm_phi]
    rcases hz with hz | hz
    · rw [Complex.mem_reProdIm] at hz
      obtain ⟨⟨h1, h2⟩, h3⟩ := hz
      have hc : Real.cos (π * z.im / 4) = 0 := by
        rcases h3 with h3 | h3
        · rw [h3]
          rw [show π * (-2 : ℝ) / 4 = -(π / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
        · rw [Set.mem_singleton_iff] at h3
          rw [h3, show π * (2 : ℝ) / 4 = π / 2 by ring, Real.cos_pi_div_two]
      rw [hc, mul_zero, mul_zero, Real.exp_zero, mul_one]
      apply hbd z h1 h2
      rcases h3 with h3 | h3
      · rw [h3]; norm_num
      · rw [Set.mem_singleton_iff] at h3; rw [h3]; norm_num
    · rw [Complex.mem_reProdIm] at hz
      obtain ⟨h1, ⟨h3, h4⟩⟩ := hz
      have him : |z.im| ≤ 2 := abs_le.2 ⟨h3, h4⟩
      rcases h1 with h1 | h1
      · rw [h1, show π * (-a + a) / 4 = 0 by ring, Real.sinh_zero, zero_mul, mul_zero,
          Real.exp_zero, mul_one]
        exact hbd z (by rw [h1]) (by rw [h1]; linarith) him
      · rw [Set.mem_singleton_iff] at h1
        have hε := hsm z h1 him
        rw [h1]
        have hs : 0 ≤ Real.sinh (π * (3 + a) / 4) := by
          rw [Real.sinh_nonneg_iff]; have := Real.pi_pos; positivity
        have hcos : Real.cos (π * z.im / 4) ≤ 1 := Real.cos_le_one _
        have : Real.exp (κ * (Real.sinh (π * (3 + a) / 4) * Real.cos (π * z.im / 4))) ≤
            Real.exp (κ * Real.sinh (π * (3 + a) / 4)) := by
          apply Real.exp_le_exp.2
          apply mul_le_mul_of_nonneg_left _ hκ
          nlinarith
        calc ‖F z‖ * Real.exp (κ * (Real.sinh (π * (3 + a) / 4) * Real.cos (π * z.im / 4)))
            ≤ ε * Real.exp (κ * Real.sinh (π * (3 + a) / 4)) :=
              mul_le_mul hε this (Real.exp_pos _).le ((norm_nonneg _).trans hε)
          _ ≤ M := hκε
  have hcl : (t : ℂ) * I ∈ closure U := by
    rw [hU, closure_reProdIm, closure_Ioo (show -a ≠ 3 by linarith), closure_Ioo (show (-2 : ℝ) ≠ 2 by norm_num),
      Complex.mem_reProdIm]
    have := abs_le.1 ht
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
      Complex.mul_im]
    constructor
    · constructor <;> simp <;> linarith
    · constructor <;> simp <;> linarith
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le hUb hΦd.diffContOnCl hfr hcl
  rw [hΦ, norm_phi] at key
  have hre : ((t : ℂ) * I).re = 0 := by simp
  have him : ((t : ℂ) * I).im = t := by simp
  rw [hre, him, zero_add] at key
  have hθ : Real.sinh (π * a / 4) * Real.cos (π / 4) ≤ Real.sinh (π * a / 4) * Real.cos (π * t / 4) := by
    apply mul_le_mul_of_nonneg_left
    · rw [← Real.cos_abs (π * t / 4)]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      · linarith [Real.pi_pos]
      · rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
        have : |(4 : ℝ)| = 4 := by norm_num
        rw [this]
        have := Real.pi_pos
        have : π * |t| ≤ π * 1 := mul_le_mul_of_nonneg_left ht this.le
        linarith
    · rw [Real.sinh_nonneg_iff]; have := Real.pi_pos; positivity
  have hpos := Real.exp_pos (κ * (Real.sinh (π * a / 4) * Real.cos (π * t / 4)))
  have h1 : ‖F (t * I)‖ ≤ M * Real.exp (-(κ * (Real.sinh (π * a / 4) * Real.cos (π * t / 4)))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos]
    exact key
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM)
  have := mul_le_mul_of_nonneg_left hθ hκ
  linarith

end ArtinGaloisProofs.e_approx
