import Mathlib

open MeasureTheory Complex Metric
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.L_b78

theorem w_int {X : Type} [MeasurableSpace X] (μ : Measure X) (F : X → ℂ) (l : X → ℝ) (T : ℝ)
    (hF : AEStronglyMeasurable F μ) (hl : Measurable l)
    (hfin : ∫⁻ x, ‖F x‖ₑ * ENNReal.ofReal (Real.exp (T * |l x|)) ∂μ < ⊤) :
    Integrable (fun x => ‖F x‖ * Real.exp (T * |l x|)) μ ∧
    ∫ x, ‖F x‖ * Real.exp (T * |l x|) ∂μ = (∫⁻ x, ‖F x‖ₑ * ENNReal.ofReal (Real.exp (T * |l x|)) ∂μ).toReal := by
  have hm : AEStronglyMeasurable (fun x => ‖F x‖ * Real.exp (T * |l x|)) μ :=
    hF.norm.mul (Real.continuous_exp.measurable.comp (measurable_const.mul hl.abs)).aestronglyMeasurable
  have he : ∀ x, ENNReal.ofReal (‖F x‖ * Real.exp (T * |l x|)) = ‖F x‖ₑ * ENNReal.ofReal (Real.exp (T * |l x|)) := by
    intro x; rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  have hI : Integrable (fun x => ‖F x‖ * Real.exp (T * |l x|)) μ := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => by positivity)]
    simp_rw [he]; exact hfin
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => by positivity) hm]
  simp_rw [he]

theorem norm_F {F : ℂ} {s : ℂ} {r T : ℝ} (hs : |s.re| ≤ T) :
    ‖F * exp (s * r)‖ ≤ ‖F‖ * Real.exp (T * |r|) := by
  rw [norm_mul, Complex.norm_exp]
  gcongr
  have : (s * (r : ℂ)).re = s.re * r := by simp
  rw [this]
  calc s.re * r ≤ |s.re * r| := le_abs_self _
    _ = |s.re| * |r| := abs_mul _ _
    _ ≤ T * |r| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)

theorem hol {X : Type} [MeasurableSpace X] (μ : Measure X) (F : X → ℂ) (l : X → ℝ) (T : ℝ)
    (hF : AEStronglyMeasurable F μ) (hl : Measurable l)
    (hfin : ∫⁻ x, ‖F x‖ₑ * ENNReal.ofReal (Real.exp ((T + 1) * |l x|)) ∂μ < ⊤) :
    DifferentiableOn ℂ (fun s => ∫ x, F x * exp (s * l x) ∂μ) {s | |s.re| < T} ∧
    ∀ s : ℂ, |s.re| ≤ T → Integrable (fun x => F x * exp (s * l x)) μ ∧
      ‖∫ x, F x * exp (s * l x) ∂μ‖ ≤ (∫⁻ x, ‖F x‖ₑ * ENNReal.ofReal (Real.exp ((T + 1) * |l x|)) ∂μ).toReal := by
  obtain ⟨hI, hIe⟩ := w_int μ F l (T + 1) hF hl hfin
  have hlc : Measurable fun x => ((l x : ℝ) : ℂ) := Complex.measurable_ofReal.comp hl
  have hme : ∀ s : ℂ, AEStronglyMeasurable (fun x => F x * exp (s * l x)) μ := fun s =>
    hF.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul hlc)).aestronglyMeasurable
  have hb : ∀ s : ℂ, |s.re| ≤ T → ∀ x, ‖F x * exp (s * l x)‖ ≤ ‖F x‖ * Real.exp ((T + 1) * |l x|) := by
    intro s hs x
    exact norm_F (hs.trans (le_add_of_nonneg_right zero_le_one))
  have hint : ∀ s : ℂ, |s.re| ≤ T → Integrable (fun x => F x * exp (s * l x)) μ := fun s hs =>
    hI.mono' (hme s) (Filter.Eventually.of_forall (hb s hs))
  have hU : IsOpen {s : ℂ | |s.re| < T} := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hbd : ∀ x, ∀ s ∈ {s : ℂ | |s.re| < T}, ‖F x * (exp (s * l x) * l x)‖ ≤ ‖F x‖ * Real.exp ((T + 1) * |l x|) := by
    intro x s hs
    have hs' : |s.re| ≤ T := le_of_lt hs
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have h1 : (s * (l x : ℂ)).re ≤ T * |l x| := by
      have : (s * (l x : ℂ)).re = s.re * l x := by simp
      rw [this]
      calc s.re * l x ≤ |s.re * l x| := le_abs_self _
        _ = |s.re| * |l x| := abs_mul _ _
        _ ≤ T * |l x| := mul_le_mul_of_nonneg_right hs' (abs_nonneg _)
    have h2 : |l x| ≤ Real.exp |l x| := by linarith [Real.add_one_le_exp |l x|]
    have h3 : Real.exp ((T + 1) * |l x|) = Real.exp (T * |l x|) * Real.exp |l x| := by
      rw [← Real.exp_add]; ring_nf
    rw [h3]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.mpr h1) h2 (abs_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
  have hdf : ∀ x, ∀ s ∈ {s : ℂ | |s.re| < T},
      HasDerivAt (fun s => F x * exp (s * l x)) (F x * (exp (s * l x) * l x)) s := by
    intro x s _
    have := ((hasDerivAt_id s).mul_const (l x : ℂ)).cexp.const_mul (F x)
    simpa using this
  refine ⟨?_, fun s hs => ⟨hint s hs, ?_⟩⟩
  · intro s₀ hs₀
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun s x => F x * exp (s * l x))
      (F' := fun s x => F x * (exp (s * l x) * l x)) (x₀ := s₀) (bound := fun x => ‖F x‖ * Real.exp ((T + 1) * |l x|))
      (hU.mem_nhds hs₀) (Filter.Eventually.of_forall fun s => hme s) (hint s₀ hs₀.le)
      (hF.mul ((Complex.continuous_exp.measurable.comp (measurable_const.mul hlc)).mul hlc).aestronglyMeasurable)
      (Filter.Eventually.of_forall hbd) hI (Filter.Eventually.of_forall hdf)
    exact key.2.differentiableAt.differentiableWithinAt
  · rw [← hIe]
    exact norm_integral_le_of_norm_le hI (Filter.Eventually.of_forall (hb s hs))

end GeneralLinearForms.Proofs₂.L_b78
