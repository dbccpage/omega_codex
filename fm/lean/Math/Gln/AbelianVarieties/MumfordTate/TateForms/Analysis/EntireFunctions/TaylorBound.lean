import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem taylor_coeff_cauchy_estimate {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ s : ℂ, ‖s‖ = R → ‖f s‖ ≤ M) (j : ℕ) :
    ‖iteratedDeriv j f 0 / (j.factorial : ℂ)‖ ≤ M / R ^ j := by
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) j hR
    hf.diffContOnCl (fun z hz => hM z (by simpa using hz))
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hj]
  calc ‖iteratedDeriv j f 0‖ ≤ j.factorial * M / R ^ j := h
    _ = M / R ^ j * j.factorial := by ring

theorem taylor_tail_le_third_pow {f : ℂ → ℂ} (hf : Differentiable ℂ f) {M : ℝ}
    (hM : ∀ s : ℂ, ‖s‖ = 3 → ‖f s‖ ≤ M) (D : ℕ) :
    ‖f 1 - ∑ j ∈ Finset.range (D + 1), iteratedDeriv j f 0 / (j.factorial : ℂ)‖
      ≤ M * (1 / 3) ^ D := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 3 (by norm_num))
  have H := Complex.hasSum_taylorSeries_of_entire hf 0 1
  have e : (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • ((1 : ℂ) - 0) ^ n • iteratedDeriv n f 0)
      = fun n : ℕ => iteratedDeriv n f 0 / (n.factorial : ℂ) := by
    funext m; simp [div_eq_inv_mul]
  rw [e] at H
  have H2 := (hasSum_nat_add_iff' (D + 1)).mpr H
  have hg : HasSum (fun m : ℕ => M * (1 / 3) ^ (D + 1) * (1 / 3) ^ m)
      (M * (1 / 3) ^ (D + 1) * (1 - 1 / 3)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have key := H2.norm_le_of_bounded hg (fun i =>
    (taylor_coeff_cauchy_estimate hf (R := 3) (by norm_num) hM (i + (D + 1))).trans (le_of_eq (by
      rw [_root_.one_div_pow, _root_.one_div_pow, pow_add]; field_simp)))
  have hp : (0 : ℝ) ≤ (1 / 3) ^ D := by positivity
  calc _ ≤ M * (1 / 3) ^ (D + 1) * (1 - 1 / 3)⁻¹ := key
    _ = M * (1 / 3) ^ D / 2 := by rw [pow_succ]; ring
    _ ≤ M * (1 / 3) ^ D := by nlinarith [mul_nonneg hM0 hp]

theorem exists_gaussian_approx_three_pow (z : ℂ) (D : ℕ) : ∃ w : ℂ, (∃ p q : ℤ, (3 : ℂ) ^ D * w = p + q * I) ∧
    ‖w - z‖ ≤ (1 / 3) ^ D := by
  set t : ℝ := (3 : ℝ) ^ D with ht
  have tpos : 0 < t := by positivity
  have h3 : (3 : ℂ) ^ D = ((t : ℝ) : ℂ) := by simp [ht]
  have key : ∀ y : ℝ, |(round (t * y) : ℝ) / t - y| ≤ 1 / 2 / t := by
    intro y
    rw [show (round (t * y) : ℝ) / t - y = ((round (t * y) : ℝ) - t * y) / t by
      field_simp, abs_div, abs_of_pos tpos]
    exact div_le_div_of_nonneg_right (by rw [abs_sub_comm]; exact abs_sub_round _) tpos.le
  refine ⟨⟨(round (t * z.re) : ℝ) / t, (round (t * z.im) : ℝ) / t⟩,
    ⟨round (t * z.re), round (t * z.im), ?_⟩, ?_⟩
  · rw [h3]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, tpos.ne'] <;> exact mul_div_cancel₀ _ tpos.ne'
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have a := key z.re
    have b := key z.im
    simp only [Complex.sub_re, Complex.sub_im]
    calc _ ≤ 1 / 2 / t + 1 / 2 / t := add_le_add a b
      _ = (1 / 3) ^ D := by rw [ht, _root_.one_div_pow]; ring

theorem third_pow_le_exp_neg (D : ℕ) : (1 / 3 : ℝ) ^ D ≤ Real.exp (-D) := by
  have h1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
  calc (1 / 3 : ℝ) ^ D ≤ Real.exp (-1) ^ D := pow_le_pow_left₀ (by norm_num) h1 D
    _ = Real.exp (-D) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem analytic_family_taylor_lemma {Y : (Fin n → ℂ) → (Fin g → ℂ) → ℂ}
    (an : AnalyticOnNhd ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Y p.1 p.2) Set.univ) :
    Differentiable ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Y p.1 p.2) :=
  differentiableOn_univ.mp an.differentiableOn

theorem analytic_family_on_line {Y : (Fin n → ℂ) → (Fin g → ℂ) → ℂ}
    (an : AnalyticOnNhd ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Y p.1 p.2) Set.univ)
    (x : Fin n → ℂ) (v : Fin g → ℂ) : Differentiable ℂ (fun s : ℂ => Y x (s • v)) :=
  (analytic_family_taylor_lemma an).comp ((differentiable_const x).prodMk (differentiable_id.smul_const v))

theorem pair_mem_closedBall_zero (r : ℝ) (y : Fin n → ℂ) (z : Fin g → ℂ) (hy : ‖y‖ ≤ r) (hz : ‖z‖ ≤ r) :
    ((y, z) : (Fin n → ℂ) × (Fin g → ℂ)) ∈ Metric.closedBall 0 r := by
  rw [mem_closedBall_zero_iff, norm_prod_le_iff]; exact ⟨hy, hz⟩

theorem analytic_family_bounded {Y : (Fin n → ℂ) → (Fin g → ℂ) → ℂ}
    (an : AnalyticOnNhd ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Y p.1 p.2) Set.univ) (r : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x w, ‖x‖ ≤ r → ‖w‖ ≤ r → ‖Y x w‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : (Fin n → ℂ) × (Fin g → ℂ)) r).exists_bound_of_continuousOn
    (analytic_family_taylor_lemma an).continuous.continuousOn
  exact ⟨|M|, abs_nonneg _, fun x w hx hw => (hM (x, w) (pair_mem_closedBall_zero r x w hx hw)).trans (le_abs_self _)⟩

theorem analytic_family_lipschitz {Y : (Fin n → ℂ) → (Fin g → ℂ) → ℂ}
    (an : AnalyticOnNhd ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Y p.1 p.2) Set.univ) (r : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x w w', ‖x‖ ≤ r → ‖w‖ ≤ r → ‖w'‖ ≤ r →
      ‖Y x w' - Y x w‖ ≤ L * ‖w' - w‖ := by
  have hc : Continuous (fderiv ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Y p.1 p.2)) :=
    continuousOn_univ.mp an.fderiv.continuousOn
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : (Fin n → ℂ) × (Fin g → ℂ)) r).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|L|, abs_nonneg _, fun x w w' hx hw hw' => ?_⟩
  have h := (convex_closedBall (0 : (Fin n → ℂ) × (Fin g → ℂ)) r).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => (analytic_family_taylor_lemma an) p) (fun p hp => (hL p hp).trans (le_abs_self _))
    (pair_mem_closedBall_zero r x w hx hw) (pair_mem_closedBall_zero r x w' hx hw')
  have e : ‖((x, w') : (Fin n → ℂ) × (Fin g → ℂ)) - (x, w)‖ = ‖w' - w‖ := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def]; simp
  rw [e] at h
  exact h

theorem tay_near {Y : (Fin n → ℂ) → (Fin g → ℂ) → ℂ}
    (an : AnalyticOnNhd ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Y p.1 p.2) Set.univ)
    (b : Fin g → ℂ) (κ : ℂ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ D : ℕ, ∃ (v : Fin g → ℂ) (κ' : ℂ),
      ‖v‖ ≤ C ∧ ‖κ'‖ ≤ C ∧ (∀ k, ∃ p q : ℤ, (3 : ℂ) ^ D * v k = p + q * I) ∧
      (∃ p q : ℤ, (3 : ℂ) ^ D * κ' = p + q * I) ∧
      ∀ x : Fin n → ℂ, ‖x‖ ≤ 2 → ‖κ' * tay Y v D x - κ * Y x b‖ ≤ C * Real.exp (-D) := by
  obtain ⟨M, hM0, hM⟩ := analytic_family_bounded an (3 * (‖b‖ + 1) + 2)
  obtain ⟨L, hL0, hL⟩ := analytic_family_lipschitz an (3 * (‖b‖ + 1) + 2)
  have hb0 := norm_nonneg b
  have hk0 := norm_nonneg κ
  have hP : 0 ≤ (‖κ‖ + 1) * (M + L) := mul_nonneg (by linarith) (by linarith)
  refine ⟨1 + ‖b‖ + ‖κ‖ + (‖κ‖ + 1) * (M + L) + M, by linarith, fun D => ?_⟩
  have hq0 : (0 : ℝ) ≤ (1 / 3) ^ D := by positivity
  have hq1 : (1 / 3 : ℝ) ^ D ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hqe := third_pow_le_exp_neg D
  choose w hw using fun k => exists_gaussian_approx_three_pow (b k) D
  obtain ⟨κ', hκi, hκ⟩ := exists_gaussian_approx_three_pow κ D
  have hvb : ‖w - b‖ ≤ (1 / 3) ^ D := (pi_norm_le_iff_of_nonneg hq0).mpr fun k => (hw k).2
  have hv : ‖w‖ ≤ ‖b‖ + 1 := by have := norm_sub_norm_le w b; linarith
  have hκ1 : ‖κ'‖ ≤ ‖κ‖ + 1 := by have := norm_sub_norm_le κ' κ; linarith
  refine ⟨w, κ', by linarith, by linarith, fun k => (hw k).1, hκi, fun x hx => ?_⟩
  have hx' : ‖x‖ ≤ 3 * (‖b‖ + 1) + 2 := by linarith
  have hwR : ‖w‖ ≤ 3 * (‖b‖ + 1) + 2 := by linarith
  have hbR : ‖b‖ ≤ 3 * (‖b‖ + 1) + 2 := by linarith
  have ht := taylor_tail_le_third_pow (analytic_family_on_line an x w) (M := M)
    (fun s hs => hM x (s • w) hx' (by rw [norm_smul, hs]; linarith)) D
  have e : Y x w = (fun s : ℂ => Y x (s • w)) 1 := by simp
  have ht' : ‖Y x w - tay Y w D x‖ ≤ M * (1 / 3) ^ D := by rw [e]; exact ht
  have hl := hL x b w hx' hbR hwR
  have hyb := hM x b hx' hbR
  have e1 : κ' * tay Y w D x - κ * Y x b = κ' * (tay Y w D x - Y x w) + κ' * (Y x w - Y x b)
      + (κ' - κ) * Y x b := by ring
  have a1 : ‖κ' * (tay Y w D x - Y x w)‖ ≤ (‖κ‖ + 1) * (M * (1 / 3) ^ D) := by
    rw [norm_mul, norm_sub_rev]; exact mul_le_mul hκ1 ht' (norm_nonneg _) (by linarith)
  have a2 : ‖κ' * (Y x w - Y x b)‖ ≤ (‖κ‖ + 1) * (L * (1 / 3) ^ D) := by
    rw [norm_mul]
    exact mul_le_mul hκ1 (hl.trans (mul_le_mul_of_nonneg_left hvb hL0)) (norm_nonneg _)
      (by linarith)
  have a3 : ‖(κ' - κ) * Y x b‖ ≤ (1 / 3) ^ D * M := by
    rw [norm_mul]; exact mul_le_mul hκ hyb (norm_nonneg _) hq0
  have hc0 : 0 ≤ (1 + ‖b‖ + ‖κ‖) * (1 / 3 : ℝ) ^ D := by positivity
  rw [e1]
  calc _ ≤ ‖κ' * (tay Y w D x - Y x w)‖ + ‖κ' * (Y x w - Y x b)‖ + ‖(κ' - κ) * Y x b‖ :=
        norm_add₃_le
    _ ≤ (1 + ‖b‖ + ‖κ‖ + (‖κ‖ + 1) * (M + L) + M) * (1 / 3) ^ D := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hqe (by linarith)

theorem tay_bound {Y : (Fin n → ℂ) → (Fin g → ℂ) → ℂ}
    (an : AnalyticOnNhd ℂ (fun p : (Fin n → ℂ) × (Fin g → ℂ) => Y p.1 p.2) Set.univ) (C : ℝ) :
    ∃ C' : ℝ, ∀ (D : ℕ) (v : Fin g → ℂ) (x : Fin n → ℂ), ‖v‖ ≤ C → ‖x‖ ≤ 2 →
      ‖tay Y v D x‖ ≤ C' := by
  obtain ⟨M, hM0, hM⟩ := analytic_family_bounded an (3 * |C| + 2)
  refine ⟨2 * M, fun D v x hv hx => ?_⟩
  have hC := abs_nonneg C
  have hx' : ‖x‖ ≤ 3 * |C| + 2 := by linarith
  have hv' : ‖v‖ ≤ |C| := hv.trans (le_abs_self C)
  have ht := taylor_tail_le_third_pow (analytic_family_on_line an x v) (M := M)
    (fun s hs => hM x (s • v) hx' (by rw [norm_smul, hs]; linarith)) D
  have e : Y x v = (fun s : ℂ => Y x (s • v)) 1 := by simp
  have hyv : ‖Y x v‖ ≤ M := hM x v hx' (by linarith)
  have hq1 : (1 / 3 : ℝ) ^ D ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht' : ‖Y x v - tay Y v D x‖ ≤ M * (1 / 3) ^ D := by rw [e]; exact ht
  calc ‖tay Y v D x‖ = ‖Y x v - (Y x v - tay Y v D x)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖Y x v‖ + ‖Y x v - tay Y v D x‖ := norm_sub_le _ _
    _ ≤ M + M * 1 := add_le_add hyv (ht'.trans (mul_le_mul_of_nonneg_left hq1 hM0))
    _ = 2 * M := by ring

end MumfordTateTateForms
