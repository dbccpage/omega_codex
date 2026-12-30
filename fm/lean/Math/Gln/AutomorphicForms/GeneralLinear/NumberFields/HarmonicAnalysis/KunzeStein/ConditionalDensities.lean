import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.FlagVarietyLines
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.SymmetricFunctions (Uni dg)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d n : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
local notation "𝔾" => GL (Fin (n + 1)) K
namespace cond
theorem meas_line (i : Fin n) (v : 𝔾) : Measurable fun t : K => v * gl n (transvection i.succ i.castSucc t) := (measurable_gl_transvection _ _).const_mul v
theorem R_mul (i : Fin n) {f : 𝔾 → ℝ≥0∞} (hf : Measurable f) (p : 𝔾 → ℝ≥0∞) (v : 𝔾) (hp : ∀ t, p (v * gl n (transvection i.succ i.castSucc t)) = p v) :
    R τ d n i 1 (fun g => f g * p g) v = R τ d n i 1 f v * p v := by
  simp only [R_one, hp]
  exact lintegral_mul_const _ (hf.fun_comp (meas_line i v))
theorem good (L : LF τ d Kp) (hu : St_uni τ d n) {μ : 𝔾 → ℝ≥0∞} (h : Dens τ d n μ) :
    ∀ᵐ v ∂dv τ n, μ v ≠ 0 → μ v ≠ ∞ ∧ ∀ i, R τ d n i 1 μ v ≠ 0 ∧ R τ d n i 1 μ v ≠ ∞ := by
  have hm := h.1.1
  have h1 := ae_lt_top hm (by rw [h.2]; exact ENNReal.one_ne_top)
  have h2 : ∀ᵐ v ∂dv τ n, ∀ i, R τ d n i 1 μ v ≠ ∞ := ae_all_iff.2 fun i => by
    obtain ⟨γ, gm, g1, g0⟩ := gam L
    have := ae_lt_top (μ := dv τ n) ((gm.fun_comp (meas_ent i.succ i.castSucc)).fun_mul (R_meas L i 1 hm))
      (by rw [← hu.2.2.2 i μ γ hm gm g1, h.2]; exact ENNReal.one_ne_top)
    exact this.mono fun v hv e => by rw [e, ENNReal.mul_top (g0 _)] at hv; exact lt_irrefl _ hv
  have h3 : ∀ᵐ v ∂dv τ n, ∀ i, μ v ≠ 0 → R τ d n i 1 μ v ≠ 0 := ae_all_iff.2 fun i => by
    have pm : Measurable fun g => μ g * if R τ d n i 1 μ g = 0 then 1 else 0 :=
      hm.mul (Measurable.ite (R_meas L i 1 hm (measurableSet_singleton 0)) measurable_const measurable_const)
    have := mono L hu i pm hm 0 fun v => by
      rw [R_mul i hm _ v fun t => by rw [R_const L]]
      split_ifs with e <;> simp [e]
    rw [zero_mul, nonpos_iff_eq_zero, lintegral_eq_zero_iff pm] at this
    exact this.mono fun v hv a e => a (by simpa [e] using hv)
  filter_upwards [h1, h2, h3] with v a b c e using ⟨a.ne, fun i => ⟨c i e, b i⟩⟩
theorem ex {m : ℝ≥0∞} (h : m ≠ 0) (h' : m ≠ ∞) : ∃ x, m = .ofReal (Real.exp x) :=
  ⟨Real.log m.toReal, by rw [Real.exp_log (ENNReal.toReal_pos h h'), ENNReal.ofReal_toReal h']⟩
theorem exp_sub (x y : ℝ) : ENNReal.ofReal (Real.exp x) / ENNReal.ofReal (Real.exp y) = .ofReal (Real.exp (x - y)) := by
  rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
theorem log_exp (x : ℝ) : Real.log (ENNReal.ofReal (Real.exp x)).toReal = x := by rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
theorem two_mul_exp_half_add_le (x y : ℝ) : 2 * Real.exp ((x + y) / 2) ≤ Real.exp x + Real.exp y := by
  have e : ∀ x, Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := fun x => by rw [← Real.exp_add, add_halves]
  rw [add_div, Real.exp_add, e x, e y]
  nlinarith [sq_nonneg (Real.exp (x / 2) - Real.exp (y / 2))]
theorem real_a (x y : ℝ) (a b : Fin n → ℝ) : 2 * Real.exp (1 / 2 * (x + y) + (∑ i, |x - a i - (y - b i)|) / (2 * (n + 1))) ≤
    Real.exp x + Real.exp y + ∑ i, (Real.exp x + Real.exp (x + (b i - a i)) + (Real.exp y + Real.exp (y + (a i - b i)))) := by
  set S := (∑ i, |x - a i - (y - b i)|) / (2 * (n + 1)) with hS
  have hp : ∀ i ∈ Finset.univ, 0 ≤ Real.exp x + Real.exp (x + (b i - a i)) + (Real.exp y + Real.exp (y + (a i - b i))) := fun _ _ => by positivity
  by_cases h : ∃ i, 2 * S ≤ |x - a i - (y - b i)|
  · obtain ⟨i, h⟩ := h
    have h1 := Finset.single_le_sum hp (Finset.mem_univ i)
    have h2 := two_mul_exp_half_add_le x (x + (b i - a i))
    have h3 := two_mul_exp_half_add_le y (y + (a i - b i))
    have := Real.exp_pos x
    have := Real.exp_pos y
    have := Real.exp_pos ((x + (x + (b i - a i))) / 2)
    have := Real.exp_pos ((y + (y + (a i - b i))) / 2)
    rcases le_abs.1 h with h | h
    · have := Real.exp_le_exp.2 (show 1 / 2 * (x + y) + S ≤ (x + (x + (b i - a i))) / 2 by linarith); linarith
    · have := Real.exp_le_exp.2 (show 1 / 2 * (x + y) + S ≤ (y + (y + (a i - b i))) / 2 by linarith); linarith
  · push Not at h
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (h i).le
    rw [eq_div_iff (by positivity)] at hS
    rw [← hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have := Real.exp_le_exp.2 (show 1 / 2 * (x + y) + S ≤ (x + y) / 2 by linarith)
    have := Finset.sum_nonneg hp
    linarith [two_mul_exp_half_add_le x y]
theorem quo (L : LF τ d Kp) (hu : St_uni τ d n) {μ ν : 𝔾 → ℝ≥0∞} (h : Dens τ d n μ) (h' : Dens τ d n ν) (i : Fin n) :
    Measurable (fun v => μ v + μ v * (R τ d n i 1 ν v / R τ d n i 1 μ v)) ∧ ∫⁻ v, μ v + μ v * (R τ d n i 1 ν v / R τ d n i 1 μ v) ∂dv τ n ≤ 2 := by
  have pm := h.1.1.fun_mul ((R_meas L i 1 h'.1.1).fun_div (R_meas L i 1 h.1.1))
  refine ⟨h.1.1.add pm, ?_⟩
  rw [lintegral_add_left h.1.1, h.2, ← one_add_one_eq_two]
  refine add_le_add le_rfl ((mono L hu i pm h'.1.1 1 fun v => ?_).trans_eq (by rw [h'.2, mul_one]))
  rw [R_mul i h.1.1 _ v fun t => by rw [R_const L, R_const L], one_mul]
  exact ENNReal.mul_div_le
theorem lintegral_sqrt_mul_exp_le (L : LF τ d Kp) (hu : St_uni τ d n) {μ ν : 𝔾 → ℝ≥0∞} (h : Dens τ d n μ) (h' : Dens τ d n ν) :
    ∫⁻ v, (μ v * ν v) ^ (1 / 2 : ℝ) * .ofReal (Real.exp ((∑ i, |ell τ d n μ i v - ell τ d n ν i v|) / (2 * (n + 1)))) ∂dv τ n ≤ 2 * (n + 1) := by
  rw [← ENNReal.mul_le_mul_iff_right (a := 2) two_ne_zero ENNReal.ofNat_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  calc _ ≤ ∫⁻ v, μ v + ν v + ∑ i, (μ v + μ v * (R τ d n i 1 ν v / R τ d n i 1 μ v) + (ν v + ν v * (R τ d n i 1 μ v / R τ d n i 1 ν v))) ∂dv τ n := by
        refine lintegral_mono_ae ?_
        filter_upwards [good L hu h, good L hu h'] with v g g'
        by_cases a : μ v = 0
        · simp [a]
        by_cases a' : ν v = 0
        · simp [a']
        obtain ⟨x, hx⟩ := ex a (g a).1
        obtain ⟨y, hy⟩ := ex a' (g' a').1
        choose p hp using fun i => ex ((g a).2 i).1 ((g a).2 i).2
        choose q hq using fun i => ex ((g' a').2 i).1 ((g' a').2 i).2
        simp only [ell, hx, hy, hp, hq, exp_sub, exp_add, exp_rpow, log_exp]
        have := ENNReal.ofReal_le_ofReal (real_a x y p q)
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at this
        refine this.trans (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le ?_))
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        exact Finset.sum_le_sum fun i _ => ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le ENNReal.ofReal_add_le)
    _ ≤ 1 + 1 + ∑ _i : Fin n, ((2 : ℝ≥0∞) + 2) := by
        rw [lintegral_add_left (h.1.1.fun_add h'.1.1), lintegral_add_left h.1.1, h.2, h'.2,
          lintegral_finset_sum _ fun i _ => (quo L hu h h' i).1.fun_add (quo L hu h' h i).1]
        refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
        rw [lintegral_add_left (quo L hu h h' i).1]
        exact add_le_add (quo L hu h h' i).2 (quo L hu h' h i).2
    _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc _ ≤ 1 + 1 + n * ((2 : ℝ≥0∞) + 2) + 2 := le_self_add
          _ = _ := by ring

theorem real_b (l : Fin n → ℝ) : ∃ κ : Fin (n + 1) → ℝ, ∀ x : Fin (n + 1) → ℝ, ∑ j, x j = 0 →
    ∑ j : Fin n, |x j.succ - κ j.succ| ≤ (2 * n ^ 2 + 1) * ∑ i : Fin n, |l i + (x i.succ - x i.castSucc)| := by
  set M := (∑ j, Fin.partialSum l j) / (n + 1) with hM
  refine ⟨fun j => M - Fin.partialSum l j, fun x hx => ?_⟩
  set S := ∑ i : Fin n, |l i + (x i.succ - x i.castSucc)|
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set u : Fin (n + 1) → ℝ := fun j => x j - (M - Fin.partialSum l j) with hu
  have h1 : ∀ j, |u 0 - u j| ≤ j.val * S := fun j => by
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      have : |l i + (x i.succ - x i.castSucc)| ≤ S := Finset.single_le_sum (f := fun i : Fin n => |l i + (x i.succ - x i.castSucc)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have e : u 0 - u i.succ = u 0 - u i.castSucc - (l i + (x i.succ - x i.castSucc)) := by simp only [hu, Fin.partialSum_succ]; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at ih ⊢
      linarith
  have h2 : ∀ j, |u 0 - u j| ≤ n * S := fun j => (h1 j).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_of_lt_succ j.2)) S0)
  have h3 : ∑ j, u j = 0 := by
    rw [eq_div_iff (by positivity)] at hM
    simp only [hu, Finset.sum_sub_distrib, hx, ← hM, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h4 : |u 0| ≤ n * S := by
    have := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j)
    rw [Finset.sum_sub_distrib, h3, sub_zero] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast] at this
    exact le_of_mul_le_mul_left this (by positivity)
  have h5 : ∀ j : Fin n, j ∈ Finset.univ → |u j.succ| ≤ 2 * n * S := fun j _ => by
    have := abs_sub (u 0) (u 0 - u j.succ)
    rw [sub_sub_cancel] at this
    linarith [h2 j.succ]
  refine (Finset.sum_le_sum h5).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith
theorem ell_a (hr : St_root τ d n) {μ : 𝔾 → ℝ≥0∞} (h : IsBorelEquivariant d n (rho n) μ) (i : Fin n) (g : 𝔾) (t : Fin (n + 1) → Kˣ) (a : μ g ≠ 0) (b : μ g ≠ ∞)
    (c : R τ d n i 1 μ g ≠ 0 ∧ R τ d n i 1 μ g ≠ ∞) : ell τ d n μ i (g * dg t) = ell τ d n μ i g + (lg d (t i.succ).val - lg d (t i.castSucc).val) := by
  obtain ⟨x, hx⟩ := ex a b
  obtain ⟨y, hy⟩ := ex c.1 c.2
  rw [ell, ell, isBorelEquivariant_mul_diagonal h, isBorelEquivariant_mul_diagonal (isBorelEquivariant_intertwiner_swap hr h i), hx, hy]
  simp only [exp_sub, exp_add, log_exp]
  have : ∀ j, (-rho n j - rho n j) * lg d (t j).val = (-rho n j - (rho n ∘ Equiv.swap i.castSucc i.succ) j) * lg d (t j).val +
      ((if j = i.succ then lg d (t j).val else 0) - if j = i.castSucc then lg d (t j).val else 0) := fun j => by
    by_cases e : j = i.castSucc
    · subst e; simp [(ne i).symm, rho]; ring
    by_cases e' : j = i.succ
    · subst e'; simp [ne i, rho]; ring
    simp [e, e', Equiv.swap_apply_of_ne_of_ne e e']
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring
theorem sum_logModulus_eq_zero {t : Fin n → K} (h : ∀ i, t i ≠ 0) : ∑ j, lg d ((Fin.cons (∏ i, t i)⁻¹ t : Fin (n + 1) → K) j) = 0 := by
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, lg, Real.log_pow, norm_inv, Real.log_inv, norm_prod]
  rw [Real.log_prod fun i _ => norm_ne_zero_iff.2 (h i), ← Finset.mul_sum]; ring
end cond
open cond
theorem cond (L : LF τ d Kp) (hl : St_line τ d) (hu : St_uni τ d n) (hr : St_root τ d n) (hf : St_flag τ d n) : St_cond τ d n := by
  refine ⟨fun μ ν h h' => lintegral_sqrt_mul_exp_le L hu h h', fun m hm θ hθ c hc => ?_⟩
  have := sigmaFinite_mulHaar L
  have := sFinite_dy L (n := n)
  obtain ⟨C, hC, hf⟩ := hf θ hθ
  have hc' : 0 < c / (2 * n ^ 2 + 1) := by positivity
  obtain ⟨B, hB, hl⟩ := hl.2.2 _ hc' _ hc'
  have hBn : B ^ n ≠ ∞ := ENNReal.pow_ne_top hB.ne
  refine ⟨C * B ^ n, ENNReal.mul_lt_top hC hBn.lt_top, fun μ l h => ?_⟩
  have Fm : Measurable fun g : 𝔾 => DD n μ g ^ θ * .ofReal (Real.exp (-c * ∑ i, |ell τ d n μ i g - l i|)) := by
    have := measurable_DD h.1.1
    have := ell_meas L h.1.1
    fun_prop
  rw [(hm.2.2.2 _ Fm).1]
  refine le_trans ?_ (mul_le_mul_left (hf μ h) _)
  rw [← lintegral_mul_const' _ _ hBn]
  refine lintegral_mono_ae ((good L hu h).mono fun v g => ?_)
  rw [← lintegral_mul_const' _ _ hBn]
  refine lintegral_mono_ae (ae_uni.mono fun y hy => ?_)
  obtain ⟨κ, hκ⟩ := real_b fun i => ell τ d n μ i v - l i
  have pm : ∀ j : Fin n, Measurable fun t : K => min ((.ofReal (Real.exp (-κ j.succ)) * md d t) ^ (c / (2 * n ^ 2 + 1)))
      ((.ofReal (Real.exp (-κ j.succ)) * md d t) ^ (-(c / (2 * n ^ 2 + 1)))) := fun j =>
    ((measurable_modulus₂.const_mul _).pow_const _).min ((measurable_modulus₂.const_mul _).pow_const _)
  have hb := lint_pi (dm τ d) B n _ pm fun j => hl _ (ENNReal.ofReal_pos.2 (Real.exp_pos _)) ENNReal.ofReal_lt_top
  refine le_trans ?_ (mul_le_mul_right hb _)
  rw [lintegral_unimodularTorusMeasure (Fm.fun_comp (measurable_const_mul (v * y))),
    ← lintegral_const_mul _ (Finset.measurable_fun_prod _ fun j _ => (pm j).fun_comp (measurable_pi_apply j))]
  refine lintegral_mono_ae ((ae_pi L).mono fun t ht => ?_)
  have h0 : ∀ j, (Fin.cons (∏ i, t i)⁻¹ t : Fin (n + 1) → K) j ≠ 0 := fun j =>
    Fin.cases (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ht i)) ht j
  have e : gl n (diagonal (Fin.cons (∏ i, t i)⁻¹ t)) = dg fun j => Units.mk0 _ (h0 j) := gl_diagonal_eq fun j => Units.mk0 _ (h0 j)
  simp only [e, DD_mul_dg h.1]
  by_cases a : μ v = 0
  · rw [DD, isBorelEquivariant_mul_unipotent h.1 v hy, a, zero_mul, ENNReal.zero_rpow_of_pos (by linarith [hθ.1]), zero_mul, zero_mul]
  refine mul_le_mul_right ?_ _
  have e2 := fun i => ell_a hr h.1 i (v * y) (fun j => Units.mk0 _ (h0 j)) (by rwa [isBorelEquivariant_mul_unipotent h.1 v hy]) (by rw [isBorelEquivariant_mul_unipotent h.1 v hy]; exact (g a).1)
    (by rw [isBorelEquivariant_mul_unipotent (isBorelEquivariant_intertwiner_swap hr h.1 i) v hy]; exact (g a).2 i)
  have e3 := hκ _ (sum_logModulus_eq_zero (d := d) ht)
  simp only [e2, ell_y hr h.1 _ v hy, Units.val_mk0, add_sub_right_comm]
  calc _ ≤ ∏ j : Fin n, ENNReal.ofReal (Real.exp (-(c / (2 * n ^ 2 + 1)) * |lg d (t j) - κ j.succ|)) := by
        rw [exp_sum, ← Finset.mul_sum]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have := mul_le_mul_of_nonneg_left e3 hc'.le
        rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)] at this
        simp only [Fin.cons_succ] at this ⊢
        linarith
    _ ≤ _ := Finset.prod_le_prod' fun j _ => by
        rw [md_eq_ofReal_exp_lg (ht j), exp_add, exp_rpow, exp_rpow]
        refine le_min (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
        · nlinarith [neg_abs_le (lg d (t j) - κ j.succ)]
        · nlinarith [le_abs_self (lg d (t j) - κ j.succ)]
end GeneralLinearForms.KunzeStein
