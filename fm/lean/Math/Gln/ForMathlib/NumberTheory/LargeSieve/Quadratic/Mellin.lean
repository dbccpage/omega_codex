import Gln.ForMathlib.NumberTheory.LargeSieve.Quadratic.Proof.Defs
import Gln.ForMathlib.Analysis.GammaNorm

open Finset ArithmeticFunction

namespace Science.LargeSieve.Quadratic

private theorem norm_pow_mul_norm_Gamma_le {z : ℂ} (hz : 0 < z.re) : ‖z‖ ^ 3 * ‖Complex.Gamma z‖ ≤ Real.Gamma (z.re + 3) := by
  have hn (k : ℝ) (hk : 0 ≤ k) : ‖z‖ ≤ ‖z + k‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im]
    nlinarith
  have h0 (k : ℝ) (hk : 0 ≤ k) : z + k ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have e : Complex.Gamma (z + 3) = (z + (2 : ℝ)) * ((z + (1 : ℝ)) * (z * Complex.Gamma z)) := by
    have a := Complex.Gamma_add_one z (by simpa using h0 0 le_rfl)
    have b := Complex.Gamma_add_one (z + (1 : ℝ)) (h0 1 zero_le_one)
    have c := Complex.Gamma_add_one (z + (2 : ℝ)) (h0 2 zero_le_two)
    push_cast at *
    rw [show z + 3 = z + 2 + 1 by ring, c, show z + 2 = z + 1 + 1 by ring, b, a]
  have := norm_Gamma_le (z := z + 3) (by simp; linarith)
  rw [e] at this
  simp only [norm_mul, Complex.add_re, Complex.re_ofNat] at this
  refine le_trans ?_ this
  calc _ = ‖z‖ * (‖z‖ * (‖z‖ * ‖Complex.Gamma z‖)) := by ring
    _ ≤ _ := by gcongr <;> exact hn _ (by norm_num)

open MeasureTheory Complex in
private theorem exists_exp_eq_integral {σ : ℝ} (h0 : 0 < σ) : ∃ ρ : ℝ → ℂ, Continuous ρ ∧
    Integrable (fun τ : ℝ => ‖ρ τ‖ * ‖(σ + τ * I : ℂ)‖) ∧
    ∀ t : ℝ, 0 < t → (Real.exp (-Real.pi * t ^ 4) : ℂ) = ∫ τ : ℝ, ρ τ * (t : ℂ) ^ (-(σ + τ * I)) := by
  let f : ℝ → ℂ := fun x => Real.exp (-x)
  let g : ℝ → ℂ := fun t => f (Real.pi * t ^ (4 : ℝ))
  have hre (τ : ℝ) : ((σ + τ * I : ℂ) / 4).re = σ / 4 := by simp
  have hm (τ : ℝ) : mellin g (σ + τ * I) =
      (4⁻¹ : ℝ) • ((Real.pi : ℂ) ^ (-((σ + τ * I) / 4)) * Complex.Gamma ((σ + τ * I) / 4)) := by
    have := mellin_comp_rpow (fun t => f (Real.pi * t)) (σ + τ * I) 4
    rw [mellin_comp_mul_left _ _ Real.pi_pos] at this
    rw [Complex.Gamma_eq_integral (by rw [hre]; positivity), GammaIntegral_eq_mellin]
    exact this.trans (by simp [f])
  have hc : Continuous fun τ : ℝ => mellin g (σ + τ * I) := by
    simp only [hm]
    have h1 : Continuous fun τ : ℝ => (Real.pi : ℂ) ^ (-((σ + τ * I) / 4)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
    suffices Continuous fun τ : ℝ => Complex.Gamma ((σ + τ * I) / 4) by fun_prop
    · refine continuous_iff_continuousAt.2 fun τ => ContinuousAt.comp (f := fun τ : ℝ => ((σ + τ * I : ℂ) / 4))
        (Complex.differentiableAt_Gamma _ fun m h => ?_).continuousAt (by fun_prop)
      have := congrArg Complex.re h
      rw [hre] at this
      simp at this
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
  have hs (τ : ℝ) : σ ≤ ‖(σ + τ * I : ℂ)‖ := by
    simpa [abs_of_pos h0] using Complex.abs_re_le_norm (σ + τ * I)
  have hi : Integrable (fun τ : ℝ => ‖mellin g (σ + τ * I)‖ * ‖(σ + τ * I : ℂ)‖) := by
    set m := min 1 (σ ^ 2) with hmd
    have hm0 : 0 < m := by positivity
    refine (integrable_inv_one_add_sq.const_mul
      (16 * Real.pi ^ (-(σ / 4)) * Real.Gamma (σ / 4 + 3) / m)).mono' (by fun_prop) (.of_forall fun τ => ?_)
    have h1 := norm_pow_mul_norm_Gamma_le (z := (σ + τ * I) / 4) (by rw [hre]; positivity)
    rw [hre, norm_div] at h1
    have h2 : m * (1 + τ ^ 2) ≤ ‖(σ + τ * I : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I]
      nlinarith [min_le_left 1 (σ ^ 2), min_le_right 1 (σ ^ 2), sq_nonneg τ]
    rw [Real.norm_of_nonneg (by positivity), hm, norm_smul, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      neg_re, hre]
    set n := ‖(σ + τ * I : ℂ)‖
    set G := ‖Complex.Gamma ((σ + τ * I) / 4)‖
    have hG : 0 ≤ G := norm_nonneg _
    have hn : 0 ≤ n := norm_nonneg _
    have hp : 0 < Real.pi ^ (-(σ / 4)) := by positivity
    simp only [norm_inv, Real.norm_ofNat, Complex.norm_ofNat] at h1 ⊢
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    calc _ ≤ 4⁻¹ * (Real.pi ^ (-(σ / 4)) * G) * n * n ^ 2 := by gcongr
      _ = 16 * Real.pi ^ (-(σ / 4)) * ((n / 4) ^ 3 * G) := by ring
      _ ≤ _ := by gcongr
  have hv : VerticalIntegrable (mellin g) σ := by
    refine (hi.const_mul σ⁻¹).mono' hc.aestronglyMeasurable (.of_forall fun τ => ?_)
    rw [← div_eq_inv_mul, le_div_iff₀ h0]
    gcongr
    exact hs τ
  have hg : MellinConvergent g σ := by
    refine (MellinConvergent.comp_rpow (f := fun t => f (Real.pi * t)) (by norm_num)).2
      ((MellinConvergent.comp_mul_left Real.pi_pos).2 ?_)
    have := Complex.GammaIntegral_convergent (s := σ / (4 : ℝ)) (by simp; positivity)
    simpa [MellinConvergent, f, mul_comm] using this
  refine ⟨fun τ => (1 / (2 * Real.pi) : ℝ) * mellin g (σ + τ * I), by fun_prop, ?_, fun t ht => ?_⟩
  · simpa only [norm_mul, mul_assoc] using hi.const_mul ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖
  · have := mellinInv_mellin_eq σ g ht hg hv (by
      refine Continuous.continuousAt ?_
      simp only [g, f]
      fun_prop (disch := norm_num))
    rw [mellinInv] at this
    have e : g t = (Real.exp (-Real.pi * t ^ 4) : ℂ) := by
      simp only [g, f]
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, neg_mul]
    rw [← e, ← this, Complex.real_smul, ← integral_const_mul]
    congr 1
    ext τ
    rw [smul_eq_mul]
    ring

open Complex in
private theorem norm_ceil_cpow_sub_le {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (τ : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖((⌈v⌉₊ : ℝ) : ℂ) ^ (-(σ + τ * I)) - (v : ℂ) ^ (-(σ + τ * I))‖ ≤
      ‖(σ + τ * I : ℂ)‖ * (2 / σ * if v ≤ 1 then v ^ (-σ) else v ^ (-σ - 1)) := by
  have hs : σ ≤ ‖(σ + τ * I : ℂ)‖ := by
    simpa [abs_of_pos h0] using Complex.abs_re_le_norm (σ + τ * I)
  have hc := Nat.le_ceil v
  split_ifs with h
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith), norm_cpow_eq_rpow_re_of_pos hv]
    have e : (-(σ + τ * I : ℂ)).re = -σ := by simp
    rw [e]
    have := Real.rpow_le_rpow_of_nonpos hv hc (by linarith : -σ ≤ 0)
    calc _ ≤ σ * (2 / σ * v ^ (-σ)) := by
          rw [← mul_assoc, mul_div_cancel₀ _ h0.ne']; linarith
      _ ≤ _ := by gcongr
  · have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := Set.Ici v)
      (f := fun y : ℝ => (y : ℂ) ^ (-(σ + τ * I))) (f' := fun y : ℝ => -(σ + τ * I) * (y : ℂ) ^ (-(σ + τ * I) - 1))
      (C := ‖(σ + τ * I : ℂ)‖ * v ^ (-σ - 1))
      (fun y hy => (hasDerivAt_ofReal_cpow_const (hv.trans_le hy).ne' (fun h => by
        rw [neg_eq_zero] at h
        rw [h, norm_zero] at hs
        linarith)).hasDerivWithinAt)
      (fun y hy => by
        rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (hv.trans_le hy)]
        have e : (-(σ + τ * I : ℂ) - 1).re = -σ - 1 := by simp
        rw [e]
        gcongr ?_ * ?_
        exact Real.rpow_le_rpow_of_nonpos hv hy (by linarith))
      (convex_Ici v) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hc)
    refine this.trans ?_
    have h2 : ‖(⌈v⌉₊ : ℝ) - v‖ ≤ 2 / σ := by
      rw [Real.norm_of_nonneg (by linarith), le_div_iff₀ h0]
      nlinarith [Nat.ceil_lt_add_one hv.le]
    rw [mul_assoc, mul_comm (2 / σ)]
    gcongr

open MeasureTheory in
private theorem psi_eq_integral {t : ℝ} (ht : 0 < t) : psi t = ∫ v in Set.Ioi (0 : ℝ),
    (Real.exp (-Real.pi * (t * (⌈v⌉₊ : ℝ)) ^ 4) - Real.exp (-Real.pi * (t * v) ^ 4)) := by
  have i1 : IntegrableOn (fun v : ℝ => Real.exp (-Real.pi * (t * v) ^ 4)) (Set.Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := (4 : ℕ)) (b := Real.pi * t ^ 4) (by norm_num)
      (by norm_num) (by positivity)
    refine this.congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_zero, one_mul, Real.rpow_natCast]
    congr 1
    ring
  have i2 : IntegrableOn (fun v : ℝ => Real.exp (-Real.pi * (t * (⌈v⌉₊ : ℝ)) ^ 4)) (Set.Ioi 0) := by
    refine Integrable.mono' i1 (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
    have : 0 < v := hv
    gcongr
    exact Nat.le_ceil v
  have hU : (⋃ c : ℕ, Set.Ioc (c : ℝ) (c + 1)) = Set.Ioi 0 := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    refine ⟨fun ⟨c, h, _⟩ => c.cast_nonneg.trans_lt h, fun h => ⟨⌈v⌉₊ - 1, ?_⟩⟩
    have := Nat.ceil_pos.2 h
    rw [Nat.cast_pred this]
    exact ⟨by linarith [Nat.ceil_lt_add_one h.le], by linarith [Nat.le_ceil v]⟩
  rw [integral_sub i2 i1, psi]
  congr 1
  · rw [← hU] at i2 ⊢
    rw [integral_iUnion (fun _ => measurableSet_Ioc) (fun i j hij => ?_) i2]
    · refine tsum_congr fun c => ?_
      rw [setIntegral_congr_fun (g := fun _ => Real.exp (-Real.pi * (t * (c + 1)) ^ 4)) measurableSet_Ioc
        fun v hv => ?_]
      · simp
      · have : ⌈v⌉₊ = c + 1 := (Nat.ceil_eq_iff (by omega)).2 (by simpa using hv)
        simp [this]
    · rw [Function.onFun, Set.disjoint_left]
      intro v h h'
      have a : ⌈v⌉₊ = i + 1 := (Nat.ceil_eq_iff (by omega)).2 (by simpa using h)
      have b : ⌈v⌉₊ = j + 1 := (Nat.ceil_eq_iff (by omega)).2 (by simpa using h')
      omega
  · have := integral_comp_mul_left_Ioi (fun v => Real.exp (-Real.pi * v ^ 4)) 0 ht
    rw [this, mul_zero, smul_eq_mul, div_eq_inv_mul]

theorem exists_psi_eq_integral {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : ∃ ρ : ℝ → ℂ, MeasureTheory.Integrable ρ ∧
    ∀ t : ℝ, 0 < t → (psi t : ℂ) = ∫ τ : ℝ, ρ τ * (t : ℂ) ^ (-(σ + τ * Complex.I)) := by
  open MeasureTheory Complex in
  obtain ⟨ρ, hc, hi, hρ⟩ := exists_exp_eq_integral h0
  let k : ℝ → ℝ → ℂ := fun τ v => ((⌈v⌉₊ : ℝ) : ℂ) ^ (-(σ + τ * I)) - (v : ℂ) ^ (-(σ + τ * I))
  have hh : IntegrableOn (fun v : ℝ => if v ≤ 1 then v ^ (-σ) else v ^ (-σ - 1)) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (r := -σ) (by linarith))).congr_fun (fun v hv => ?_)
        measurableSet_Ioc
      simp [hv.2]
    · refine (integrableOn_Ioi_rpow_of_lt (a := -σ - 1) (by linarith) one_pos).congr_fun (fun v hv => ?_)
        measurableSet_Ioi
      simp [not_le.2 (Set.mem_Ioi.1 hv)]
  have hF (t : ℝ) (ht : 0 < t) : Integrable (Function.uncurry fun τ v : ℝ => ρ τ * (t : ℂ) ^ (-(σ + τ * I)) * k τ v)
      (volume.prod (volume.restrict (Set.Ioi 0))) := by
    refine ((hi.const_mul (t ^ (-σ))).mul_prod (Integrable.const_mul hh (2 / σ))).mono'
      (Measurable.aestronglyMeasurable ?_) ?_
    · have := hc.measurable
      simp only [k]
      unfold Function.uncurry
      fun_prop
    · have : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Set.Ioi 0))), 0 < p.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [this] with p hp
      simp only [Function.uncurry, norm_mul]
      rw [norm_cpow_eq_rpow_re_of_pos ht, show (-(σ + p.1 * I : ℂ)).re = -σ by simp]
      calc _ ≤ ‖ρ p.1‖ * t ^ (-σ) * _ :=
            mul_le_mul_of_nonneg_left (norm_ceil_cpow_sub_le h0 h1 p.1 hp) (by positivity)
        _ = _ := by ring
  refine ⟨fun τ => ρ τ * ∫ v in Set.Ioi (0 : ℝ), k τ v, ?_, fun t ht => ?_⟩
  · simpa [Function.uncurry, integral_const_mul] using (hF 1 one_pos).integral_prod_left
  · have hρi (x : ℝ) (hx : 0 < x) : Integrable fun τ : ℝ => ρ τ * (x : ℂ) ^ (-(σ + τ * I)) := by
      refine (hi.const_mul (x ^ (-σ) / σ)).mono' (Measurable.aestronglyMeasurable ?_) (.of_forall fun τ => ?_)
      · have := hc.measurable
        fun_prop
      · have hs : σ ≤ ‖(σ + τ * I : ℂ)‖ := by
          simpa [abs_of_pos h0] using Complex.abs_re_le_norm (σ + τ * I)
        rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, show (-(σ + τ * I : ℂ)).re = -σ by simp]
        calc _ = x ^ (-σ) / σ * (‖ρ τ‖ * σ) := by field_simp
          _ ≤ _ := by gcongr
    rw [psi_eq_integral ht, ← integral_complex_ofReal]
    calc _ = ∫ v in Set.Ioi (0 : ℝ), ∫ τ : ℝ, ρ τ * (t : ℂ) ^ (-(σ + τ * I)) * k τ v := by
          refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
          have hv : 0 < v := hv
          have hc' : (0 : ℝ) < ⌈v⌉₊ := hv.trans_le (Nat.le_ceil v)
          rw [ofReal_sub, hρ _ (mul_pos ht hc'), hρ _ (mul_pos ht hv), ← integral_sub (hρi _ (mul_pos ht hc')) (hρi _ (mul_pos ht hv))]
          congr 1
          ext τ
          rw [ofReal_mul, ofReal_mul, mul_cpow_ofReal_nonneg ht.le hc'.le, mul_cpow_ofReal_nonneg ht.le hv.le]
          simp only [k]
          ring
      _ = _ := by
          rw [← integral_integral_swap (hF t ht)]
          congr 1
          ext τ
          rw [integral_const_mul]
          ring

end Science.LargeSieve.Quadratic
