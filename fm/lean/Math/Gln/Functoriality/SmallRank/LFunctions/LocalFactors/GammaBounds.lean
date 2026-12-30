import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.Statement
open Complex MeasureTheory Set
namespace LocalFactorsTheory

def ExpStrips (f : ℂ → ℂ) : Prop := ∀ a b : ℝ, ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧
  ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ K * Real.exp (C * |s.im|)

lemma norm_Gamma_le {w : ℂ} (hw : 0 < w.re) : ‖Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw, GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [norm_cpow_eq_rpow_re_of_pos hx]; simp

lemma norm_sin_le' (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖cexp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [norm_exp]; apply Real.exp_le_exp.2; simpa using le_abs_self _
  have h2 : ‖cexp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [norm_exp]; apply Real.exp_le_exp.2; simpa using neg_le_abs _
  have := norm_sub_le (cexp (-z * I)) (cexp (z * I))
  rw [Complex.sin, norm_div, norm_mul, norm_I]; simp only [Complex.norm_ofNat]; linarith

lemma norm_inv_Gamma_le_exp (N : ℕ) : ∀ a : ℝ, ∃ K, 0 ≤ K ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ 1 / 2 + N → 1 ≤ |s.im| →
    ‖(Gamma s)⁻¹‖ ≤ K * Real.exp (Real.pi * |s.im|) := by
  induction N with
  | zero =>
    intro a
    have hc : ContinuousOn Real.Gamma (Icc (1 / 2) (1 - a)) := fun x hx =>
      (Real.differentiableAt_Gamma fun m hm => by
        have : (0:ℝ) ≤ m := m.cast_nonneg
        linarith [hx.1]).continuousAt.continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨|M|, abs_nonneg _, fun s h1 h2 h3 => ?_⟩
    simp only [Nat.cast_zero, add_zero] at h2
    have hre : (1 - s).re = 1 - s.re := by simp
    have g1 : Gamma (1 - s) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [hre]; linarith)
    have g0 : Gamma s ≠ 0 := Complex.Gamma_ne_zero fun m hm => by
      rw [hm] at h3; norm_num at h3
    have e := Complex.Gamma_mul_Gamma_one_sub s
    have hs : Complex.sin (Real.pi * s) ≠ 0 := fun h => by
      rw [h, div_zero] at e; exact mul_ne_zero g0 g1 e
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have e2 : (Gamma s)⁻¹ = Gamma (1 - s) * Complex.sin (Real.pi * s) / Real.pi := by
      rw [eq_div_iff hs] at e
      rw [eq_div_iff hp, inv_mul_eq_iff_eq_mul₀ g0, ← mul_assoc, e]
    have b1 : ‖Gamma (1 - s)‖ ≤ |M| := by
      refine (norm_Gamma_le (by rw [hre]; linarith)).trans ?_
      have := hM (1 - s).re ⟨by rw [hre]; linarith, by rw [hre]; linarith⟩
      exact (le_abs_self _).trans (this.trans (le_abs_self _))
    have b2 := norm_sin_le' (Real.pi * s)
    have : (Real.pi * s : ℂ).im = Real.pi * s.im := by simp
    rw [this, abs_mul, abs_of_pos Real.pi_pos] at b2
    rw [e2, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    refine (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans ?_
    gcongr
  | succ N ih =>
    intro a
    obtain ⟨K, hK, h⟩ := ih (a - 1)
    refine ⟨K, hK, fun s h1 h2 h3 => ?_⟩
    have hi : (s - 1).im = s.im := by simp
    have h4 := h (s - 1) (by simp; linarith) (by push_cast at h2; simp; linarith) (by rwa [hi])
    have hn : 1 ≤ ‖s - 1‖ := (hi ▸ h3).trans (abs_im_le_norm _)
    have h0 : s - 1 ≠ 0 := fun h => by rw [h] at hn; norm_num at hn
    have := Complex.Gamma_add_one (s - 1) h0
    rw [sub_add_cancel] at this
    rw [hi] at h4
    rw [this, mul_inv, norm_mul, norm_inv (s - 1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)).trans h4

lemma box_bd {f : ℂ → ℂ} (hf : Continuous f) (a b T : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| ≤ T → ‖f s‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Icc a b ×ℂ Icc (-T) T)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨|M|, abs_nonneg _, fun s h1 h2 h3 =>
    (hM s ⟨⟨h1, h2⟩, abs_le.1 h3⟩).trans (le_abs_self _)⟩

lemma expStrips_inv_Gamma : ExpStrips fun s => (Gamma s)⁻¹ := fun a b => by
  obtain ⟨N, hN⟩ := exists_nat_ge b
  obtain ⟨K, hK, h⟩ := norm_inv_Gamma_le_exp N a
  obtain ⟨M, hM, h'⟩ := box_bd differentiable_one_div_Gamma.continuous a b 1
  refine ⟨K + M, Real.pi, by positivity, Real.pi_pos.le, fun s h1 h2 => ?_⟩
  have e1 : 1 ≤ Real.exp (Real.pi * |s.im|) := Real.one_le_exp (by positivity)
  rcases le_total 1 |s.im| with h3 | h3
  · have := h s h1 (by linarith) h3; nlinarith
  · have := h' s h1 h2 h3; nlinarith

lemma BddStrips.exp {f : ℂ → ℂ} (h : BddStrips f) : ExpStrips f := fun a b => by
  obtain ⟨C, hC⟩ := h a b
  exact ⟨|C|, 0, abs_nonneg _, le_rfl, fun s h1 h2 => by
    simpa using (hC s h1 h2).trans (le_abs_self _)⟩

lemma ExpStrips.mul {f g : ℂ → ℂ} (hf : ExpStrips f) (hg : ExpStrips g) :
    ExpStrips fun s => f s * g s := fun a b => by
  obtain ⟨K, C, hK, hC, h⟩ := hf a b
  obtain ⟨K', C', hK', hC', h'⟩ := hg a b
  refine ⟨K * K', C + C', by positivity, by positivity, fun s h1 h2 => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h s h1 h2) (h' s h1 h2) (norm_nonneg _) (by positivity)

lemma ExpStrips.prod {ι : Type} (S : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i, ExpStrips (f i)) :
    ExpStrips fun s => ∏ i ∈ S, f i s := by
  classical
  induction S using Finset.induction_on with
  | empty => exact BddStrips.exp fun a b => ⟨1, by simp⟩
  | insert i S hi ih => simpa only [Finset.prod_insert hi] using (hf i).mul ih

lemma ExpStrips.shift {f : ℂ → ℂ} (hf : ExpStrips f) (m : ℂ) : ExpStrips fun s => f (s + m) :=
  fun a b => by
  obtain ⟨K, C, hK, hC, h⟩ := hf (a + m.re) (b + m.re)
  refine ⟨K * Real.exp (C * |m.im|), C, by positivity, hC, fun s h1 h2 => ?_⟩
  refine (h (s + m) (by simpa) (by simpa)).trans ?_
  rw [mul_assoc, ← Real.exp_add, add_im]
  have := abs_add_le s.im m.im
  gcongr; nlinarith

lemma ExpStrips.half {f : ℂ → ℂ} (hf : ExpStrips f) : ExpStrips fun s => f (s / 2) :=
  fun a b => by
  obtain ⟨K, C, hK, hC, h⟩ := hf (a / 2) (b / 2)
  refine ⟨K, C, hK, hC, fun s h1 h2 => ?_⟩
  refine (h (s / 2) (by simp; linarith) (by simp; linarith)).trans ?_
  have : |(s / 2).im| ≤ |s.im| := by
    simp only [div_ofNat_im, abs_div]; norm_num
  gcongr

lemma cpow_bdd {q : ℝ} (hq : 0 < q) : BddStrips fun s => (q : ℂ) ^ s := fun a b => by
  refine ⟨q ^ a + q ^ b, fun s h1 h2 => ?_⟩
  rw [norm_cpow_eq_rpow_re_of_pos hq]
  have := Real.rpow_pos_of_pos hq a; have := Real.rpow_pos_of_pos hq b
  rcases le_total q 1 with h | h
  · linarith [Real.rpow_le_rpow_of_exponent_ge hq h h1]
  · linarith [Real.rpow_le_rpow_of_exponent_le h h2]

lemma expStrips_inv_GammaReal : ExpStrips fun s => (Gammaℝ s)⁻¹ := by
  have := ((cpow_bdd Real.pi_pos).exp.mul expStrips_inv_Gamma).half
  convert this using 2 with s
  rw [Gammaℝ_def, mul_inv, neg_div, cpow_neg, inv_inv]

lemma fin_exp {q : ℝ} (hq : 0 < q) (α : ℂ) : ExpStrips fun s => 1 - α * (q : ℂ) ^ (-s) := by
  refine BddStrips.exp fun a b => ?_
  obtain ⟨C, hC⟩ := cpow_bdd hq (-b) (-a)
  refine ⟨1 + ‖α‖ * C, fun s h1 h2 => (norm_sub_le _ _).trans ?_⟩
  have := hC (-s) (by simpa) (by simpa)
  rw [norm_one, norm_mul]; gcongr

lemma LocalLFactorData.inv_exp (F : LocalLFactorData) (h : ∀ j, 1 < F.q j) : ExpStrips F.inv :=
  (ExpStrips.prod _ fun j => expStrips_inv_GammaReal.shift (F.μ j)).mul
    (ExpStrips.prod _ fun j => fin_exp (zero_lt_one.trans (h j)) _)

lemma LocalLFactorData.inv_diff (F : LocalLFactorData) (h : ∀ j, 1 < F.q j) : Differentiable ℂ F.inv := by
  refine Differentiable.mul (Differentiable.fun_finsetProd fun j _ => ?_)
    (Differentiable.fun_finsetProd fun j _ => ?_)
  · exact differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _)
  · have : (F.q j : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (h j)).ne'
    exact (differentiable_const _).sub
      ((differentiable_id.neg.const_cpow (Or.inl this)).const_mul _)

theorem partialL : PartialLFunctionEntireBounded := fun F Λ h hΛ hb =>
  ⟨hΛ.mul (F.inv_diff h), fun a b => by
    obtain ⟨K, C, -, -, h⟩ := (hb.exp.mul (F.inv_exp h)) a b
    exact ⟨K, C, h⟩⟩

end LocalFactorsTheory
