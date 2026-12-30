import Mathlib

open MeasureTheory Complex Metric Filter
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeepCharacterEntireness

theorem norm_exp_mul_ofReal₂ (w : ℂ) (x : ℝ) : ‖exp (w * x)‖ = Real.exp (w.re * x) := by
  rw [Complex.norm_exp]; congr 1; simp

theorem norm_F {F : ℂ} {s : ℂ} {r T : ℝ} (hs : |s.re| ≤ T) :
    ‖F * exp (s * r)‖ ≤ ‖F‖ * Real.exp (T * |r|) := by
  rw [norm_mul, norm_exp_mul_ofReal₂]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  calc s.re * r ≤ |s.re * r| := le_abs_self _
    _ = |s.re| * |r| := abs_mul _ _
    _ ≤ T * |r| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)

theorem hol {X : Type} [MeasurableSpace X] (μ : Measure X) (F : X → ℂ) (l : X → ℝ) (T : ℝ)
    (hF : AEStronglyMeasurable F μ) (hl : Measurable l)
    (hI : Integrable (fun x => ‖F x‖ * Real.exp ((T + 1) * |l x|)) μ) :
    DifferentiableOn ℂ (fun s => ∫ x, F x * exp (s * l x) ∂μ) {s | |s.re| < T} := by
  have hlc : Measurable fun x => ((l x : ℝ) : ℂ) := Complex.measurable_ofReal.comp hl
  have hme : ∀ s : ℂ, AEStronglyMeasurable (fun x => F x * exp (s * l x)) μ := fun s =>
    hF.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul hlc)).aestronglyMeasurable
  have hb : ∀ s : ℂ, |s.re| ≤ T → ∀ x, ‖F x * exp (s * l x)‖ ≤ ‖F x‖ * Real.exp ((T + 1) * |l x|) := by
    intro s hs x
    exact norm_F (hs.trans (le_add_of_nonneg_right zero_le_one))
  have hint : ∀ s : ℂ, |s.re| ≤ T → Integrable (fun x => F x * exp (s * l x)) μ := fun s hs =>
    hI.mono' (hme s) (Eventually.of_forall (hb s hs))
  have hU : IsOpen {s : ℂ | |s.re| < T} := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hbd : ∀ x, ∀ s ∈ {s : ℂ | |s.re| < T}, ‖F x * (exp (s * l x) * l x)‖ ≤ ‖F x‖ * Real.exp ((T + 1) * |l x|) := by
    intro x s hs
    have hs' : |s.re| ≤ T := le_of_lt hs
    rw [norm_mul, norm_mul, norm_exp_mul_ofReal₂, Complex.norm_real, Real.norm_eq_abs]
    have h1 : s.re * l x ≤ T * |l x| := by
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
  intro s₀ hs₀
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun s x => F x * exp (s * l x))
    (F' := fun s x => F x * (exp (s * l x) * l x)) (x₀ := s₀) (bound := fun x => ‖F x‖ * Real.exp ((T + 1) * |l x|))
    (hU.mem_nhds hs₀) (Eventually.of_forall fun s => hme s) (hint s₀ hs₀.le)
    (hF.mul ((Complex.continuous_exp.measurable.comp (measurable_const.mul hlc)).mul hlc).aestronglyMeasurable)
    (Eventually.of_forall hbd) hI (Eventually.of_forall hdf)
  exact key.2.differentiableAt.differentiableWithinAt

theorem aestronglyMeasurable_of_integrable_mul_exp {X : Type} [MeasurableSpace X] (μ : Measure X) (F : X → ℂ) (l : X → ℝ) (hl : Measurable l) (σ : ℝ)
    (h : Integrable (fun x => F x * exp (σ * l x)) μ) : AEStronglyMeasurable F μ := by
  have hc : Measurable fun x => exp (-(σ : ℂ) * l x) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.measurable_ofReal.comp hl))
  refine (h.1.mul hc.aestronglyMeasurable).congr (Eventually.of_forall fun x => ?_)
  have e : exp (σ * l x : ℂ) * exp (-(σ : ℂ) * l x) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  simp only [Pi.mul_apply]
  rw [mul_assoc, e, mul_one]

theorem integrable_mul_exp_of_re {X : Type} [MeasurableSpace X] (μ : Measure X) (F : X → ℂ) (l : X → ℝ) (hl : Measurable l) (s : ℂ)
    (h : Integrable (fun x => F x * exp (s.re * l x)) μ) :
    Integrable (fun x => F x * exp (s * l x)) μ := by
  refine h.norm.mono' ((aestronglyMeasurable_of_integrable_mul_exp μ F l hl _ h).mul
    (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.measurable_ofReal.comp hl))).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, norm_exp_mul_ofReal₂, norm_exp_mul_ofReal₂]; simp

theorem half {X : Type} [MeasurableSpace X] (μ : Measure X) (F : X → ℂ) (l : X → ℝ) (hl : Measurable l) (A : Set X)
    (hA : MeasurableSet A) (hA0 : ∀ x ∈ A, 0 ≤ l x) (σ₀ : ℝ)
    (hI : ∀ σ ≥ σ₀, Integrable (fun x => F x * exp (σ * l x)) μ) :
    Differentiable ℂ (fun s => ∫ x, A.indicator F x * exp (s * l x) ∂μ) ∧
    ∀ σ ≥ σ₀, ∀ s : ℂ, s.re ≤ σ → Integrable (fun x => A.indicator F x * exp (s * l x)) μ ∧
      ‖∫ x, A.indicator F x * exp (s * l x) ∂μ‖ ≤ ∫ x, ‖F x‖ * Real.exp (σ * l x) ∂μ := by
  have hF : AEStronglyMeasurable F μ := aestronglyMeasurable_of_integrable_mul_exp μ F l hl σ₀ (hI σ₀ le_rfl)
  have hlc : Measurable fun x => ((l x : ℝ) : ℂ) := Complex.measurable_ofReal.comp hl
  have hme : ∀ s : ℂ, AEStronglyMeasurable (fun x => A.indicator F x * exp (s * l x)) μ := fun s =>
    (hF.indicator hA).mul (Complex.continuous_exp.measurable.comp (measurable_const.mul hlc)).aestronglyMeasurable
  have hN : ∀ σ : ℝ, σ₀ ≤ σ → Integrable (fun x => ‖F x‖ * Real.exp (σ * l x)) μ := by
    intro σ hσ
    refine (hI σ hσ).norm.congr (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, norm_exp_mul_ofReal₂, Complex.ofReal_re]
  have hb : ∀ (σ : ℝ) (s : ℂ), s.re ≤ σ → ∀ x, ‖A.indicator F x * exp (s * l x)‖ ≤ ‖F x‖ * Real.exp (σ * l x) := by
    intro σ s hs x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, norm_mul, norm_exp_mul_ofReal₂]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (hA0 x hx))) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hx, zero_mul, norm_zero]; positivity
  have hint : ∀ σ ≥ σ₀, ∀ s : ℂ, s.re ≤ σ → Integrable (fun x => A.indicator F x * exp (s * l x)) μ :=
    fun σ hσ s hs => (hN σ hσ).mono' (hme s) (Eventually.of_forall (hb σ s hs))
  refine ⟨?_, fun σ hσ s hs => ⟨hint σ hσ s hs,
    norm_integral_le_of_norm_le (hN σ hσ) (Eventually.of_forall (hb σ s hs))⟩⟩
  intro s₀
  have hT : σ₀ ≤ (|s₀.re| + 1 + |σ₀|) + 1 := by
    have := le_abs_self σ₀; have := abs_nonneg s₀.re; linarith
  have hIb : Integrable (fun x => ‖A.indicator F x‖ * Real.exp (((|s₀.re| + 1 + |σ₀|) + 1) * |l x|)) μ := by
    refine (hN _ hT).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (hF.indicator hA).norm.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hl.abs)).aestronglyMeasurable
    · by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, abs_of_nonneg (hA0 x hx), Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖F x‖ * Real.exp (((|s₀.re| + 1 + |σ₀|) + 1) * l x))]
      · rw [Set.indicator_of_notMem hx, norm_zero, zero_mul, norm_zero]; positivity
  have hd := hol μ (A.indicator F) l (|s₀.re| + 1 + |σ₀|) (hF.indicator hA) hl hIb
  have hU : IsOpen {s : ℂ | |s.re| < |s₀.re| + 1 + |σ₀|} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hs₀ : s₀ ∈ {s : ℂ | |s.re| < |s₀.re| + 1 + |σ₀|} := by
    show |s₀.re| < |s₀.re| + 1 + |σ₀|; have := abs_nonneg σ₀; linarith
  exact hd.differentiableAt (hU.mem_nhds hs₀)

end GeneralLinearForms.Proofs₂.DeepCharacterEntireness
