import Mathlib

open Filter Complex Matrix MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SquareNormLipschitzBound

theorem sq_le (φ φ' : ℝ → ℂ) (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t) (hc : ContinuousOn φ' (Icc 0 1)) :
    ‖φ 1 - φ 0‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖φ' t‖ ^ 2 := by
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hi : IntervalIntegrable φ' volume 0 1 := ContinuousOn.intervalIntegrable (by rwa [hu])
  have hn : IntervalIntegrable (fun t => ‖φ' t‖) volume 0 1 := ContinuousOn.intervalIntegrable (by rw [hu]; exact hc.norm)
  have hn2 : IntervalIntegrable (fun t => ‖φ' t‖ ^ 2) volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact hc.norm.pow 2)
  have h1 : ∫ t in (0 : ℝ)..1, φ' t = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (by rwa [hu] at ht)) hi
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ t in (0 : ℝ)..1, ‖φ' t‖ := ⟨_, rfl⟩
  have h2 : ‖φ 1 - φ 0‖ ≤ m := by
    rw [← h1, hm]; exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have h3 : 0 ≤ ∫ t in (0 : ℝ)..1, (‖φ' t‖ ^ 2 - (2 * m) * ‖φ' t‖ + m ^ 2) :=
    intervalIntegral.integral_nonneg zero_le_one (fun t _ => by nlinarith [sq_nonneg (‖φ' t‖ - m)])
  rw [intervalIntegral.integral_add (hn2.sub (hn.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hn2 (hn.const_mul _), intervalIntegral.integral_const_mul, ← hm,
    intervalIntegral.integral_const] at h3
  have h4 : ‖φ 1 - φ 0‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  simp only [sub_zero, one_smul] at h3
  nlinarith

theorem ofReal_norm_sub_sq_le_lintegral_deriv_sq (φ φ' : ℝ → ℂ) (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t) (hc : ContinuousOn φ' (Icc 0 1)) :
    ENNReal.ofReal (‖φ 1 - φ 0‖ ^ 2) ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖φ' t‖ ^ 2) := by
  refine (ENNReal.ofReal_le_ofReal (sq_le φ φ' hd hc)).trans ?_
  have hI : IntegrableOn (fun t => ‖φ' t‖ ^ 2) (Ioc (0 : ℝ) 1) :=
    ((hc.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall fun t => by positivity)]

theorem sum_sq {P : Type} [Fintype P] (m : P → ℝ) (d : P → ℂ) (K : ℝ) (hm : ∀ p, |m p| ≤ K) :
    ‖∑ p, (m p : ℂ) * d p‖ ^ 2 ≤ (Fintype.card P * K ^ 2) * ∑ p, ‖d p‖ ^ 2 := by
  have h1 : ‖∑ p, (m p : ℂ) * d p‖ ≤ K * ∑ p, ‖d p‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hm p) (norm_nonneg _)
  have h2 : (∑ p, ‖d p‖) ^ 2 ≤ Fintype.card P * ∑ p, ‖d p‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun p => ‖d p‖)
  calc ‖∑ p, (m p : ℂ) * d p‖ ^ 2 ≤ (K * ∑ p, ‖d p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = K ^ 2 * (∑ p, ‖d p‖) ^ 2 := by ring
    _ ≤ K ^ 2 * (Fintype.card P * ∑ p, ‖d p‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

theorem core {X P : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ] [Fintype P] (φ : X → ℝ → ℂ) (m : P → ℝ → ℝ)
    (d : P → ℝ → X → ℂ) (K B : ℝ)
    (hder : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (φ x) (∑ p, (m p t : ℂ) * d p t x) t)
    (hcont : ∀ x, ContinuousOn (fun t => ∑ p, (m p t : ℂ) * d p t x) (Icc 0 1))
    (hm : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, |m p t| ≤ K)
    (hmeas : ∀ p, Measurable fun q : X × ℝ => d p q.2 q.1)
    (hB : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (‖d p t x‖ ^ 2) ∂μ ≤ ENNReal.ofReal B) :
    ∫⁻ x, ENNReal.ofReal (‖φ x 1 - φ x 0‖ ^ 2) ∂μ ≤ ENNReal.ofReal (Fintype.card P * K ^ 2) * (Fintype.card P * ENNReal.ofReal B) := by
  set c : ℝ≥0∞ := ENNReal.ofReal (Fintype.card P * K ^ 2) with hc
  have hΨ : Measurable fun q : X × ℝ => c * ∑ p, ENNReal.ofReal (‖d p q.2 q.1‖ ^ 2) :=
    (Finset.measurable_sum _ fun p _ => ((hmeas p).norm.pow_const 2).ennreal_ofReal).const_mul c
  have hmx : ∀ p t, Measurable fun x => ENNReal.ofReal (‖d p t x‖ ^ 2) := fun p t =>
    ((((hmeas p).comp (measurable_prodMk_right (y := t))).norm.pow_const 2).ennreal_ofReal)
  calc ∫⁻ x, ENNReal.ofReal (‖φ x 1 - φ x 0‖ ^ 2) ∂μ
      ≤ ∫⁻ x, (∫⁻ t in Ioc (0 : ℝ) 1, c * ∑ p, ENNReal.ofReal (‖d p t x‖ ^ 2)) ∂μ := by
        refine lintegral_mono fun x => (ofReal_norm_sub_sq_le_lintegral_deriv_sq _ _ (hder x) (hcont x)).trans ?_
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        have ht' := Ioc_subset_Icc_self ht
        refine (ENNReal.ofReal_le_ofReal (sum_sq (fun p => m p t) (fun p => d p t x) K fun p => hm p t ht')).trans ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity]
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, c * ∑ p, ENNReal.ofReal (‖d p t x‖ ^ 2) ∂μ :=
        lintegral_lintegral_swap hΨ.aemeasurable
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, c * (Fintype.card P * ENNReal.ofReal B) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        have ht' := Ioc_subset_Icc_self ht
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun p _ => hmx p t), lintegral_finsetSum _ fun p _ => hmx p t]
        refine mul_le_mul_right ((Finset.sum_le_sum fun p _ => hB p t ht').trans ?_) c
        simp
    _ = c * (Fintype.card P * ENNReal.ofReal B) := by simp

end GeneralLinearForms.GodementJacquet.SquareNormLipschitzBound
