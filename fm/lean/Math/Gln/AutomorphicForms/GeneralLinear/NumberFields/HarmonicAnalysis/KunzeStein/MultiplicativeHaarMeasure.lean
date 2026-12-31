import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Basic
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
namespace line

theorem lint_mul (L : LF τ d Kp) {a : K} (h : a ≠ 0) {f : K → ℝ≥0∞} (hf : Measurable f) : ∫⁻ t, f (a * t) ∂dm τ d = ∫⁻ t, f t ∂dm τ d := by
  have e := lint_scal L h (f := fun t => (md d t)⁻¹ * f t) (measurable_modulus₂.inv.mul hf)
  have hm : Measurable fun t => f (a * t) := hf.comp (measurable_const_mul a)
  have i0 : (md d a)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (md_apply_ne_top a)
  have i1 : (md d a)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (md_ne_zero_of_ne_zero h)
  rw [lintegral_mulHaar hm, lintegral_mulHaar hf, ← ENNReal.mul_right_inj i0 i1, ← e, ← lintegral_const_mul' _ _ i1]
  refine lintegral_congr fun t => ?_
  rw [modulus_mul₃, ENNReal.mul_inv (Or.inl (md_ne_zero_of_ne_zero h)) (Or.inl (md_apply_ne_top a)), mul_assoc]

theorem lint_inv (L : LF τ d Kp) {g : K → ℝ≥0∞} (hg : Measurable g) : ∫⁻ t, g t⁻¹ ∂dm τ d = ∫⁻ t, g t ∂dm τ d := by
  have := sigmaFinite_mulHaar L
  rcases eq_or_ne (dm τ d) 0 with h0 | h0
  · simp [h0]
  obtain ⟨f, fp, fm, fi⟩ := exists_pos_lintegral_lt_of_sigmaFinite (dm τ d) (ε := 1) one_ne_zero
  have hf : Measurable fun x => (f x : ℝ≥0∞) := fm.coe_nnreal_ennreal
  have i0 : ∫⁻ x, (f x : ℝ≥0∞) ∂dm τ d ≠ 0 := by
    rw [Ne, lintegral_eq_zero_iff hf]
    intro h
    apply h0
    rw [← ae_eq_bot, ← eventually_false_iff_eq_bot]
    exact h.mono fun x hx => (fp x).ne' (by simpa using hx)
  rw [← ENNReal.mul_right_inj i0 fi.ne_top]
  calc _ = ∫⁻ y, ∫⁻ x, (f (y * x) : ℝ≥0∞) * g y⁻¹ ∂dm τ d ∂dm τ d := by
        rw [← lintegral_const_mul' _ _ fi.ne_top]
        refine lintegral_congr_ae ((ae_mulHaar_ne_zero L).mono fun y hy => ?_)
        beta_reduce
        rw [lintegral_mul_const _ (by fun_prop), lint_mul L hy hf]
    _ = ∫⁻ x, ∫⁻ y, (f (y * x) : ℝ≥0∞) * g y⁻¹ ∂dm τ d ∂dm τ d := lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x, ∫⁻ y, (f y : ℝ≥0∞) * g (y⁻¹ * x) ∂dm τ d ∂dm τ d := by
        refine lintegral_congr_ae ((ae_mulHaar_ne_zero L).mono fun x hx => ?_)
        beta_reduce
        rw [← lint_mul L hx (f := fun y => (f y : ℝ≥0∞) * g (y⁻¹ * x)) (by fun_prop)]
        refine lintegral_congr fun y => ?_
        rw [mul_comm y x, mul_inv, mul_comm x⁻¹, mul_assoc, inv_mul_cancel₀ hx, mul_one]
    _ = ∫⁻ y, ∫⁻ x, (f y : ℝ≥0∞) * g (y⁻¹ * x) ∂dm τ d ∂dm τ d := lintegral_lintegral_swap (by fun_prop)
    _ = _ := by
        rw [← lintegral_mul_const _ hf]
        refine lintegral_congr_ae ((ae_mulHaar_ne_zero L).mono fun y hy => ?_)
        beta_reduce
        rw [lintegral_const_mul _ (by fun_prop), lint_mul L (inv_ne_zero hy) hg]

theorem modulus_pow₃ (t : K) (k : ℕ) : md d (t ^ k) = md d t ^ k := by simp only [md, enorm_pow, ← pow_mul, mul_comm]
theorem modulus_mono₃ {s t : K} (h : ‖s‖ ≤ ‖t‖) : md d s ≤ md d t := by
  rw [md_eq_ofReal_norm_pow, md_eq_ofReal_norm_pow]; gcongr
theorem md_zpow_of_ne_zero {t : K} (h : t ≠ 0) (k : ℤ) : md d (t ^ k) = md d t ^ k := by
  rcases k with k | k
  · simp [modulus_pow₃]
  · rw [zpow_negSucc, zpow_negSucc, modulus_inv (pow_ne_zero _ h), modulus_pow₃]
theorem one_lt_modulus (L : LF τ d Kp) {t : K} (h : 1 < ‖t‖) : 1 < md d t := by
  rw [md_eq_ofReal_norm_pow, ENNReal.one_lt_ofReal]; exact one_lt_pow₀ h L.pos.ne'

def psi (d : ℕ) (a : ℝ) (t : K) : ℝ≥0∞ := if ‖t‖ ≤ 1 then md d t ^ a else 0
theorem psi_meas (a : ℝ) : Measurable (psi d a : K → ℝ≥0∞) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) (measurable_modulus₂.pow_const a) measurable_const

theorem psi_one (L : LF τ d Kp) : ∫⁻ t, psi d 1 t ∂dm τ d < ∞ := by
  have := L.haar
  rw [lintegral_mulHaar (psi_meas 1)]
  refine lt_of_le_of_lt ?_ ((isCompact_closedBall (0 : K) 1).measure_lt_top (μ := τ))
  rw [← lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
  refine lintegral_mono fun t => ?_
  by_cases h : ‖t‖ ≤ 1
  · rw [psi, if_pos h, Set.indicator_of_mem (by simpa using h), ENNReal.rpow_one]
    exact ENNReal.inv_mul_le_one _
  · simp [psi, h]

theorem psi_fin (L : LF τ d Kp) {a : ℝ} (ha : 0 < a) : ∫⁻ t, psi d a t ∂dm τ d < ∞ := by
  obtain ⟨u, hu⟩ := L.nt
  have u0 : u ≠ 0 := norm_pos_iff.1 (one_pos.trans hu)
  have hQ := one_lt_modulus L hu
  set q : ℝ≥0∞ := (md d u)⁻¹ ^ a with hq
  have q1 : q < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 hQ) ha
  have hm := psi_meas (K := K) (d := d) 1
  calc _ ≤ ∫⁻ t, ∑' k : ℕ, q ^ k * md d u * psi d 1 (u ^ k * t) ∂dm τ d := by
        refine lintegral_mono_ae ((ae_mulHaar_ne_zero L).mono fun t ht => ?_)
        by_cases h : ‖t‖ ≤ 1
        swap
        · simp [psi, h]
        have tp := norm_pos_iff.2 ht
        obtain ⟨k, h1, h2⟩ := exists_nat_pow_near ((one_le_inv₀ tp).2 h) hu
        refine le_trans ?_ (ENNReal.le_tsum k)
        have h3 : ‖u ^ k * t‖ ≤ 1 := by
          rw [norm_mul, norm_pow]; exact (le_mul_inv_iff₀ tp).1 (by simpa using h1)
        have h4 : md d (1 : K) ≤ md d (u * (u ^ k * t)) := modulus_mono₃ (by
          rw [← mul_assoc, ← pow_succ', norm_mul, norm_pow, norm_one]; exact (mul_inv_le_iff₀ tp).1 (by simpa using h2.le))
        have h5 : md d t ≤ md d (u⁻¹ ^ k) := modulus_mono₃ (by
          rw [norm_pow, norm_inv, inv_pow]; exact (le_inv_comm₀ tp (by positivity)).2 h1)
        rw [modulus_one₂, modulus_mul₃] at h4
        rw [modulus_pow₃, modulus_inv u0] at h5
        rw [psi, psi, if_pos h, if_pos h3, ENNReal.rpow_one, mul_assoc]
        refine le_trans ?_ (le_mul_of_one_le_right' h4)
        rw [hq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul, ENNReal.rpow_natCast]
        exact ENNReal.rpow_le_rpow h5 ha.le
    _ = ∑' k : ℕ, q ^ k * (md d u * ∫⁻ t, psi d 1 t ∂dm τ d) := by
        rw [lintegral_tsum fun k => by fun_prop]
        refine tsum_congr fun k => ?_
        rw [lintegral_const_mul _ (by fun_prop), lint_mul L (pow_ne_zero k u0) hm, mul_assoc]
    _ < ∞ := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
        exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt q1)) (ENNReal.mul_lt_top (md_apply_ne_top u).lt_top (psi_one L))
end line
open line

theorem line (L : LF τ d Kp) : St_line τ d := by
  refine ⟨fun a h => ?_, ?_, fun a ha b hb => ?_⟩
  · refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (measurable_const_mul a), lint_mul L h hf]
  · refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf measurable_inv, lint_inv L hf]
  obtain ⟨u, hu⟩ := L.nt
  have u0 : u ≠ 0 := norm_pos_iff.1 (one_pos.trans hu)
  have hQ := one_lt_modulus L hu
  have ma := psi_meas (K := K) (d := d) a
  have mb := psi_meas (K := K) (d := d) b
  refine ⟨md d u ^ a * ∫⁻ t, psi d a t ∂dm τ d + ∫⁻ t, psi d b t ∂dm τ d,
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ha.le (md_apply_ne_top u)) (psi_fin L ha), psi_fin L hb⟩, fun r r0 r1 => ?_⟩
  obtain ⟨k, h1, h2⟩ := ENNReal.exists_mem_Ico_zpow r0.ne' r1.ne hQ (md_apply_ne_top u)
  rw [ENNReal.zpow_add (md_ne_zero_of_ne_zero u0) (md_apply_ne_top u), zpow_one] at h2
  rw [← md_zpow_of_ne_zero u0] at h1 h2
  have c0 : u ^ k ≠ 0 := zpow_ne_zero k u0
  generalize u ^ k = c at h1 h2 c0
  rw [← lint_inv L mb, ← lintegral_const_mul _ ma, ← lintegral_add_left (by fun_prop),
    ← lint_mul L c0 (f := fun t => md d u ^ a * psi d a t + psi d b t⁻¹) (by fun_prop)]
  refine lintegral_mono_ae ((ae_mulHaar_ne_zero L).mono fun t ht => ?_)
  rcases le_total ‖c * t‖ 1 with h | h
  · refine (min_le_left _ _).trans (le_add_right ?_)
    rw [psi, if_pos h, ← ENNReal.mul_rpow_of_nonneg _ _ ha.le, modulus_mul₃, ← mul_assoc, mul_comm (md d u)]
    gcongr
  · refine (min_le_right _ _).trans (le_add_left ?_)
    rw [psi, if_pos (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h), modulus_inv (mul_ne_zero c0 ht), modulus_mul₃, ENNReal.rpow_neg, ENNReal.inv_rpow]
    gcongr
end GeneralLinearForms.KunzeStein
