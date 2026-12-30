import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Basic
open Filter MeasureTheory Topology
open scoped ENNReal
noncomputable section
namespace GeneralLinearForms.KunzeStein
namespace Conv

theorem scale {J X D : ℝ≥0∞} (hD : D < ∞) (h : ∀ t < ∞, t * J ≤ 1 → t * X ≤ D) : X ≤ (D + 1) * J := by
  rcases eq_or_ne J ∞ with rfl | hJ
  · simp
  rcases eq_or_ne J 0 with rfl | h0
  · by_contra hc
    have hX : X ≠ 0 := by simpa using hc
    have h1 : X ≠ ∞ := ne_top_of_le_ne_top hD.ne (by simpa using h 1 (by simp) (by simp))
    have := h ((D + 1) / X) (ENNReal.div_lt_top (by finiteness) hX) (by simp)
    rw [ENNReal.div_mul_cancel hX h1] at this
    exact absurd this (not_le.2 (ENNReal.lt_add_right hD.ne one_ne_zero))
  have := h J⁻¹ (ENNReal.inv_lt_top.2 h0.bot_lt) (by rw [ENNReal.inv_mul_cancel h0 hJ])
  calc X = J * (J⁻¹ * X) := by rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hJ, one_mul]
    _ ≤ J * (D + 1) := by gcongr; exact this.trans le_self_add
    _ = _ := mul_comm _ _

variable {Γ : Type} [Group Γ] [MeasurableSpace Γ] [MeasurableMul₂ Γ] {m : Measure Γ} [SigmaFinite m]

theorem two (hd : St_dual) (hk : KunzeSteinInequality m) {b : ℝ} (h0 : 0 < b) (h2 : b < 1 / 2) : ∃ D < ∞, ∀ G h : Γ → ℝ≥0∞, Measurable G → Measurable h → ∫⁻ s, G s ∂m ≤ 1 →
    ∫⁻ x, (∫⁻ s, G s ^ (1 - b) * h (s * x) ∂m) ^ 2 ∂m ≤ D * ∫⁻ x, h x ^ 2 ∂m := by
  obtain ⟨C, hC, hk⟩ := hk b⁻¹ (by rw [gt_iff_lt, lt_inv_comm₀ two_pos h0]; linarith)
  have hD : (C ^ b) ^ 2 < ∞ := ENNReal.pow_lt_top (ENNReal.rpow_lt_top_of_nonneg h0.le hC.ne)
  refine ⟨(C ^ b) ^ 2 + 1, by finiteness, fun G h hG hh h1 => ?_⟩
  have meas : ∀ h : Γ → ℝ≥0∞, Measurable h → Measurable fun x => ∫⁻ s, G s ^ (1 - b) * h (s * x) ∂m := fun h hh =>
    Measurable.lintegral_prod_left' (f := fun p : Γ × Γ => G p.1 ^ (1 - b) * h (p.1 * p.2)) (by fun_prop)
  have key : ∀ h : Γ → ℝ≥0∞, Measurable h → ∫⁻ x, h x ^ 2 ∂m ≤ 1 → ∫⁻ x, (∫⁻ s, G s ^ (1 - b) * h (s * x) ∂m) ^ 2 ∂m ≤ (C ^ b) ^ 2 := by
    intro h hh hh1
    have := hd Γ m 2 2 _ (C ^ b) Real.HolderConjugate.two_two (meas h hh) fun h' hh' hh1' => by
      simp only [ENNReal.rpow_two] at hh1'
      have hm : Measurable fun s => ∫⁻ x, h (s * x) * h' x ∂m :=
        Measurable.lintegral_prod_right' (f := fun p : Γ × Γ => h (p.1 * p.2) * h' p.2) (by fun_prop)
      calc _ = ∫⁻ x, ∫⁻ s, G s ^ (1 - b) * (h (s * x) * h' x) ∂m ∂m := lintegral_congr fun x => by
            rw [mul_comm, ← lintegral_mul_const _ (by fun_prop)]; simp only [mul_assoc]
        _ = ∫⁻ s, ∫⁻ x, G s ^ (1 - b) * (h (s * x) * h' x) ∂m ∂m := lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))
        _ = ∫⁻ s, G s ^ (1 - b) * ((∫⁻ x, h (s * x) * h' x ∂m) ^ b⁻¹) ^ b ∂m := lintegral_congr fun s => by
            rw [lintegral_const_mul _ (by fun_prop), ← ENNReal.rpow_mul, inv_mul_cancel₀ h0.ne', ENNReal.rpow_one]
        _ ≤ _ := ENNReal.lintegral_mul_norm_pow_le hG.aemeasurable (hm.pow_const _).aemeasurable (by linarith) h0.le (by ring)
        _ ≤ 1 ^ (1 - b) * C ^ b := mul_le_mul' (ENNReal.rpow_le_rpow h1 (by linarith)) (ENNReal.rpow_le_rpow (hk h h' hh hh' hh1 hh1') h0.le)
        _ = C ^ b := by simp
    simpa only [ENNReal.rpow_two] using this
  refine scale hD fun t _ ht => ?_
  have e : (t ^ (2⁻¹ : ℝ)) ^ 2 = t := by rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; simp
  have := key (fun x => t ^ (2⁻¹ : ℝ) * h x) (by fun_prop) (by
    simp only [mul_pow, e]; rwa [lintegral_const_mul _ (by fun_prop)])
  refine le_trans (le_of_eq ?_) this
  rw [← lintegral_const_mul _ ((meas h hh).pow_const _)]
  refine lintegral_congr fun x => ?_
  simp only [mul_left_comm _ (t ^ (2⁻¹ : ℝ))]
  rw [lintegral_const_mul _ (by fun_prop), mul_pow, e]
end Conv

theorem conv (h : St_dual) : ConvolutionBoundAnyGroup := by
  intro Γ _ _ _ _ _ _ _ _ m _ _ hk r h1 h2
  have hr : 0 < r := by linarith
  have hu0 : 0 < 1 - r⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ h1)
  have hu2 : 1 - r⁻¹ < 1 / 2 := by
    have : (2 : ℝ)⁻¹ < r⁻¹ := (inv_lt_inv₀ two_pos hr).2 h2
    linarith
  obtain ⟨b, hb1, hb2⟩ := exists_between hu2
  have hb : 0 < b := hu0.trans hb1
  obtain ⟨D, hD, H⟩ := Conv.two h hk hb hb2
  obtain ⟨a, ha⟩ : ∃ a, a = (1 - r⁻¹) / b := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ div_pos hu0 hb
  have ha1 : a < 1 := ha ▸ (div_lt_one hb).2 hb1
  refine ⟨a⁻¹ * 2, by have := (one_lt_inv₀ ha0).2 ha1; linarith, D, hD, fun F c hF hc hF1 => ?_⟩
  have := H (fun s => F s ^ r) (fun x => c x ^ a⁻¹) (by fun_prop) (by fun_prop) hF1
  simp only [ENNReal.rpow_mul, ENNReal.rpow_two]
  refine le_trans (lintegral_mono fun x => ?_) this
  refine pow_le_pow_left' ?_ 2
  rw [ENNReal.rpow_inv_le_iff ha0]
  calc _ = ∫⁻ s, ((F s ^ r) ^ (1 - b) * c (s * x) ^ a⁻¹) ^ a * (F s ^ r) ^ (1 - a) ∂m := lintegral_congr fun s => by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha0.le, ← ENNReal.rpow_mul (c _), inv_mul_cancel₀ ha0.ne', ENNReal.rpow_one, mul_right_comm, ← ENNReal.rpow_mul (F s ^ r),
          ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg (by linarith) ha0.le) (by linarith), ← ENNReal.rpow_mul]
        have : r * ((1 - b) * a + (1 - a)) = 1 := by rw [ha]; field_simp; ring
        rw [this, ENNReal.rpow_one]
    _ ≤ _ := ENNReal.lintegral_mul_norm_pow_le (Measurable.aemeasurable (by fun_prop)) (Measurable.aemeasurable (by fun_prop)) ha0.le (by linarith) (by ring)
    _ ≤ _ * 1 ^ (1 - a) := mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hF1 (by linarith))
    _ = _ := by simp
end GeneralLinearForms.KunzeStein
