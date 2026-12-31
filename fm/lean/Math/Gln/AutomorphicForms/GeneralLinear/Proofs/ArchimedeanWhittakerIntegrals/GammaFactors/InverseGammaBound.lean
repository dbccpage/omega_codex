import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels
import Gln.AutomorphicForms.GeneralLinear.Proofs.DirichletAnalysis.GammaUpperBound

open Filter Complex Set

namespace GeneralLinearForms.Proofs₂.InverseGammaBound

lemma norm_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr; simp [le_abs_self]
  have h2 : ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr; simp [neg_le_abs]
  have h3 : ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ ≤ 2 * Real.exp |z.im| :=
    (norm_sub_le _ _).trans (by linarith)
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  simp only [Complex.norm_ofNat]
  linarith

lemma inv_Gamma_eq (s : ℂ) (hs : s.re < 1) :
    (Gamma s)⁻¹ = Gamma (1 - s) * Complex.sin (Real.pi * s) / Real.pi := by
  have h := Complex.Gamma_mul_Gamma_one_sub s
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases h0 : Complex.sin (Real.pi * s) = 0
  · rw [h0, div_zero] at h
    have hg : Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have : Gamma s = 0 := (mul_eq_zero.mp h).resolve_right hg
    simp [this, h0]
  · have : Gamma s * (Gamma (1 - s) * Complex.sin (Real.pi * s) / Real.pi) = 1 := by
      rw [← mul_div_assoc, ← mul_assoc, h]; field_simp
    exact (eq_inv_of_mul_eq_one_right this).symm

lemma base (a : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ 1 / 2 →
    ‖(Gamma s)⁻¹‖ ≤ C * Real.exp (Real.pi * |s.im|) := by
  set n : ℕ := ⌈-a⌉₊
  have hn : -a ≤ n := Nat.le_ceil _
  have hM : 0 ≤ Real.Gamma (1 / 2) + Real.Gamma ((n : ℝ) + 1) :=
    add_nonneg (Real.Gamma_pos_of_pos (by norm_num)).le (Real.Gamma_pos_of_pos (by positivity)).le
  refine ⟨Real.Gamma (1 / 2) + Real.Gamma ((n : ℝ) + 1), hM, fun s h1 h2 => ?_⟩
  have hG := GeneralLinearForms.Proofs₂.DirichletAnalysis_gam1.normGamma_le (1 - s) (by simp; linarith) n (by simp; linarith)
  have hS := norm_sin_le (Real.pi * s)
  have him : |((Real.pi : ℂ) * s).im| = Real.pi * |s.im| := by
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos Real.pi_pos]
  rw [him] at hS
  rw [inv_Gamma_eq s (by linarith), norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have h3 : ‖Gamma (1 - s)‖ * ‖Complex.sin (Real.pi * s)‖ ≤
      (Real.Gamma (1 / 2) + Real.Gamma ((n : ℝ) + 1)) * Real.exp (Real.pi * |s.im|) :=
    mul_le_mul hG hS (norm_nonneg _) hM
  exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans h3

lemma rect (a b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| ≤ 1 →
    ‖(Gamma s)⁻¹‖ ≤ C := by
  have hK : IsCompact (Icc a b ×ℂ Icc (-1 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  have hc : Continuous fun s : ℂ => (Gamma s)⁻¹ := Complex.differentiable_one_div_Gamma.continuous
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s h1 h2 h3 => (hC s ?_).trans (le_max_left _ _)⟩
  exact ⟨⟨h1, h2⟩, abs_le.mp h3⟩

lemma strip (n : ℕ) : ∀ a : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ 1 / 2 + n →
    ‖(Gamma s)⁻¹‖ ≤ C * Real.exp (Real.pi * |s.im|) := by
  induction n with
  | zero => intro a; simpa using base a
  | succ n ih =>
    intro a
    obtain ⟨C1, hC1, h1⟩ := ih (a - 1)
    obtain ⟨C2, hC2, h2⟩ := rect a (1 / 2 + (n + 1 : ℕ))
    refine ⟨max C1 C2, le_max_of_le_left hC1, fun s ha hb => ?_⟩
    have hE : 1 ≤ Real.exp (Real.pi * |s.im|) :=
      Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg _))
    rcases le_or_gt |s.im| 1 with hi | hi
    · calc ‖(Gamma s)⁻¹‖ ≤ C2 := h2 s ha hb hi
        _ ≤ max C1 C2 * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hE (le_max_of_le_left hC1)
    · have hb' : (s - 1).re ≤ 1 / 2 + n := by
        push_cast at hb; simp; linarith
      have h := h1 (s - 1) (by simp; linarith) hb'
      have him : (s - 1).im = s.im := by simp
      rw [him] at h
      have hn1 : 1 ≤ ‖s - 1‖ := by
        have := Complex.abs_im_le_norm (s - 1)
        rw [him] at this; linarith
      have hne : s - 1 ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hn1; linarith
      have hG : Gamma s = (s - 1) * Gamma (s - 1) := by
        have := Complex.Gamma_add_one (s - 1) hne
        rwa [sub_add_cancel] at this
      rw [hG, mul_inv, norm_mul, norm_inv]
      calc ‖s - 1‖⁻¹ * ‖(Gamma (s - 1))⁻¹‖ ≤ 1 * ‖(Gamma (s - 1))⁻¹‖ :=
            mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn1) (norm_nonneg _)
        _ ≤ C1 * Real.exp (Real.pi * |s.im|) := by rw [one_mul]; exact h
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

theorem main : GeneralLinearForms.ArchimedeanWhittakerIntegrals.InvGammaStripBound := by
  intro a b
  obtain ⟨C, -, h⟩ := strip ⌈b⌉₊ a
  exact ⟨C, fun s h1 h2 => h s h1 (by linarith [Nat.le_ceil b])⟩

end GeneralLinearForms.Proofs₂.InverseGammaBound
