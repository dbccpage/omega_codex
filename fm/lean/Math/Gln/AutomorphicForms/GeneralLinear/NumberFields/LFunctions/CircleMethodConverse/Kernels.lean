import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.KernelBounds

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

namespace KernelSupportBounds
open ActionOperators

def cv (k k' : GA r E → ℂ) (y : GA r E) : ℂ := ∫ x, k x * k' (x⁻¹ * y) ∂.haar

theorem good_int {C : ℝ} {k : GA r E → ℂ} (h : Good C k) : Integrable k .haar :=
  ⟨h.continuous.aestronglyMeasurable, h.mass.trans_lt ENNReal.ofReal_lt_top⟩

theorem good_norm {C : ℝ} {k : GA r E → ℂ} (h : Good C k) : ∫ x, ‖k x‖ ∂.haar ≤ max C 0 := by
  have := h.mass
  rw [← ofReal_integral_norm_eq_lintegral_enorm (good_int h), ENNReal.ofReal_le_ofReal_iff'] at this
  exact this.elim le_max_of_le_left le_max_of_le_right

theorem good_mono {C C' : ℝ} {k : GA r E → ℂ} (h : Good C k) (hC : C ≤ C') : Good C' k :=
  ⟨h.continuous, h.mass.trans (ENNReal.ofReal_le_ofReal hC), h.level, fun x hx => (neg_le_neg hC).trans (h.low x hx), h.compact⟩

theorem norm_power_mul {C : ℝ} {k : GA r E → ℂ} (h : Good C k) {w : ℂ} (hw : 0 ≤ w.re) (x : GA r E) :
    ‖power w x * k x‖ ≤ Real.exp (w.re * C) * ‖k x‖ := by
  by_cases hx : k x = 0
  · simp [hx]
  · rw [norm_mul, Grand.Edge.norm_power]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [h.low x hx])) (norm_nonneg _)

theorem good_power {C : ℝ} {k : GA r E → ℂ} (h : Good C k) {w : ℂ} (hw : 0 ≤ w.re) :
    Integrable (fun x => power w x * k x) .haar :=
  ((good_int h).norm.const_mul _).mono' ((Grand.Edge.continuous_power w).mul h.continuous).aestronglyMeasurable
    (.of_forall (norm_power_mul h hw))

theorem int_shear {k k' : GA r E → ℂ} (hk : Integrable k .haar) (hk' : Integrable k' .haar) :
    Integrable (fun p : GA r E × GA r E => k p.1 * k' (p.1⁻¹ * p.2)) (Measure.haar.prod .haar) :=
  (measurePreserving_prod_inv_mul (Measure.haar : Measure (GA r E)) Measure.haar).integrable_comp_of_integrable (hk.mul_prod hk')

theorem integrable_kernelConvolution {k k' : GA r E → ℂ} (hk : Integrable k .haar) (hk' : Integrable k' .haar) : Integrable (cv k k') .haar :=
  (int_shear hk hk').integral_prod_right

theorem act_act {k k' f : GA r E → ℂ} (hk : Integrable k .haar) (hk' : Integrable k' .haar) (hf : Bc f) :
    act k (act k' f) = act (cv k k') f := by
  ext g
  obtain ⟨hc, C, hC⟩ := hf
  have hi : Integrable (fun p : GA r E × GA r E => k p.1 * k' (p.1⁻¹ * p.2) * f (g * p.2)) (Measure.haar.prod .haar) :=
    (int_shear hk hk').mul_bdd (c := C) (hc.comp (continuous_const.mul continuous_snd)).aestronglyMeasurable
      (.of_forall fun x => hC _)
  have := integral_integral_swap (f := fun x y => k x * k' (x⁻¹ * y) * f (g * y)) hi
  simp only [act, cv, ← integral_mul_const]
  rw [← this]
  congr 1; ext x
  rw [← integral_const_mul, ← integral_mul_left_eq_self (fun y => k x * k' (x⁻¹ * y) * f (g * y)) x]
  simp only [inv_mul_cancel_left, mul_assoc]

theorem cv_power_mul (k k' : GA r E → ℂ) (w : ℂ) :
    cv (fun x => power w x * k x) (fun x => power w x * k' x) = fun x => power w x * cv k k' x := by
  ext y
  simp only [cv, ← integral_const_mul]
  congr 1; ext x
  have := Grand.Jacquet.power_mul w x (x⁻¹ * y)
  rw [mul_inv_cancel_left] at this
  rw [this]; ring

theorem exists_mul_of_kernelConvolution_ne_zero {k k' : GA r E → ℂ} {y : GA r E} (h : cv k k' y ≠ 0) : ∃ x z, k x ≠ 0 ∧ k' z ≠ 0 ∧ y = x * z := by
  by_contra H
  refine h ((integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _))
  by_contra h'
  exact H ⟨x, x⁻¹ * y, left_ne_zero_of_mul h', right_ne_zero_of_mul h', (mul_inv_cancel_left _ _).symm⟩

theorem good_kernelConvolution {C C' : ℝ} {k k' : GA r E → ℂ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (h : Good C k) (h' : Good C' k') :
    Good (C + C' + C * C') (cv k k') := by
  have hCC := mul_nonneg hC hC'
  refine ⟨continuous_iff_continuousAt.2 fun y₀ => ?_, ?_, ?_, fun y hy => ?_, fun t => ?_⟩
  · obtain ⟨Ω, hΩ, hs⟩ := h'.compact (detPos y₀ + 1 + C)
    obtain ⟨M, hM⟩ := hΩ.exists_bound_of_continuousOn h'.continuous.continuousOn
    have hn : ∀ᶠ y in 𝓝 y₀, detPos y < detPos y₀ + 1 := continuous_detPos.continuousAt.eventually_lt_const (by linarith)
    refine continuousAt_of_dominated (bound := fun x => ‖k x‖ * max M 0)
      (.of_forall fun y => (h.continuous.mul (h'.continuous.comp (continuous_inv.mul continuous_const))).aestronglyMeasurable)
      (hn.mono fun y hy => .of_forall fun x => ?_) ((good_int h).norm.mul_const _)
      (.of_forall fun x => (continuous_const.mul (h'.continuous.comp (continuous_const.mul continuous_id))).continuousAt)
    by_cases hx : k x = 0
    · simp [hx]
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hz : k' (x⁻¹ * y) = 0
    · simp [hz]
    refine le_max_of_le_left (hM _ (hs _ hz ?_))
    rw [detPos_mul, detPos_inv]; linarith [h.low x hx]
  · have m1 : Measurable fun p : GA r E × GA r E => ‖k p.2 * k' (p.2⁻¹ * p.1)‖ₑ :=
      ((h.continuous.comp continuous_snd).mul (h'.continuous.comp (continuous_snd.inv.mul continuous_fst))).measurable.enorm
    calc _ ≤ ∫⁻ y, ∫⁻ x, ‖k x * k' (x⁻¹ * y)‖ₑ ∂.haar ∂.haar := lintegral_mono fun y => enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ x, ∫⁻ y, ‖k x * k' (x⁻¹ * y)‖ₑ ∂.haar ∂.haar := lintegral_lintegral_swap m1.aemeasurable
      _ = ∫⁻ x, ‖k x‖ₑ * ∫⁻ y, ‖k' y‖ₑ ∂.haar ∂.haar := by
        congr 1; ext x
        rw [← lintegral_mul_left_eq_self (fun y => ‖k' y‖ₑ) x⁻¹, ← lintegral_const_mul' _ _ enorm_ne_top]
        simp only [enorm_mul]
      _ = (∫⁻ x, ‖k x‖ₑ ∂.haar) * ∫⁻ y, ‖k' y‖ₑ ∂.haar := lintegral_mul_const _ h.continuous.measurable.enorm
      _ ≤ .ofReal C * .ofReal C' := mul_le_mul' h.mass h'.mass
      _ ≤ _ := by rw [← ENNReal.ofReal_mul hC]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · obtain ⟨m, h0, hm⟩ := h.level
    obtain ⟨m', h0', hm'⟩ := h'.level
    refine ⟨m * m', mul_ne_zero h0 h0', fun κ hκ y => ⟨?_, ?_⟩⟩
    · unfold cv
      rw [← integral_mul_left_eq_self _ κ]
      congr 1; ext x
      rw [(hm κ (Spectrum.principal_le (dvd_mul_right _ _) hκ) x).1, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    · unfold cv
      congr 1; ext x
      rw [← mul_assoc, (hm' κ (Spectrum.principal_le (dvd_mul_left _ _) hκ) _).2]
  · obtain ⟨x, z, hx, hz, rfl⟩ := exists_mul_of_kernelConvolution_ne_zero hy
    rw [detPos_mul]; linarith [h.low x hx, h'.low z hz]
  · obtain ⟨Ω, hΩ, hs⟩ := h.compact (t + C')
    obtain ⟨Ω', hΩ', hs'⟩ := h'.compact (t + C)
    refine ⟨Ω * Ω', hΩ.mul hΩ', fun y hy ht => ?_⟩
    obtain ⟨x, z, hx, hz, rfl⟩ := exists_mul_of_kernelConvolution_ne_zero hy
    rw [detPos_mul] at ht
    exact Set.mul_mem_mul (hs x hx (by linarith [h'.low z hz])) (hs' z hz (by linarith [h.low x hx]))

theorem ker_add (c : Place E → ℂ) (φ : RealMat r r E → ℂ) (R w : ℂ) (ξ : Mat r r E) :
    ker c φ (R + w) ξ = fun x => power w x * ker c φ R ξ x := by
  ext x; simp only [ker, Grand.Jacquet.power_add]; ring

theorem good_ops {φ : RealMat r r E → ℂ} {R C : ℝ} (hC : 0 ≤ C) (n : ℕ) : ∃ C' ≥ C, ∀ (a : ℕ → Place E → ℂ) (ξ : ℕ → Mat r r E),
    (∀ i, Good C (ker (a i) φ R (ξ i))) → ∃ k : GA r E → ℂ, Good C' k ∧ ∀ f, Bc f → ∀ w : ℂ, 0 ≤ w.re →
      ops a φ (R + w) ξ (n + 1) f = act (fun x => power w x * k x) f := by
  induction n with
  | zero => exact ⟨C, le_rfl, fun a ξ h => ⟨_, h 0, fun f _ w _ => by simp only [ops, ker_add]⟩⟩
  | succ n ih =>
    obtain ⟨C', hC', H⟩ := ih
    refine ⟨C' + C + C' * C, by nlinarith, fun a ξ h => ?_⟩
    obtain ⟨k, hk, hk'⟩ := H a ξ h
    refine ⟨_, good_kernelConvolution (hC.trans hC') hC hk (h (n + 1)), fun f hf w hw => ?_⟩
    rw [ops, ker_add, hk' _ (isBoundedContinuous_act (good_power (h _) hw) hf) w hw, act_act (good_power hk hw) (good_power (h _) hw) hf, cv_power_mul]

end KernelSupportBounds
open KernelSupportBounds in
theorem s_ker : St_ker E := by
  intro r hr n hn φ R hφ hR
  obtain ⟨C, hC, h⟩ := good_ker hr hφ hR
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨C', hC', H⟩ := good_ops (φ := φ) (R := R) hC n
  exact ⟨C', fun a ξ ha => ⟨fun i => good_mono (h _ _ (ha i)) hC', H a ξ fun i => h _ _ (ha i)⟩⟩

end GeneralLinearForms.Arcs
