import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Holomorphy.ExponentialIntegral

open Complex MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinInversionPair

variable {X : Type} [MeasurableSpace X]

def ExponentialIntegralTransform (ν : Measure X) (f : X → ℂ) (l : X → ℝ) (s : ℂ) : ℂ := ∫ x, f x * exp (s * l x) ∂ν

theorem norm_e (f : ℂ) (s : ℂ) (r : ℝ) : ‖f * exp (s * r)‖ = ‖f‖ * Real.exp (s.re * r) := by
  rw [norm_mul, Complex.norm_exp]; simp

theorem enorm_e (f : ℂ) (s : ℂ) (r : ℝ) :
    ‖f * exp (s * r)‖ₑ = ‖f‖ₑ * ENNReal.ofReal (Real.exp (s.re * r)) := by
  rw [enorm_mul, ← ofReal_norm (exp (s * r)), Complex.norm_exp]; simp

theorem aestronglyMeasurable_mul_exp_change {ν : Measure X} {f : X → ℂ} {l : X → ℝ} (hl : Measurable l) (c s : ℂ)
    (h : AEStronglyMeasurable (fun x => f x * exp (c * l x)) ν) :
    AEStronglyMeasurable (fun x => f x * exp (s * l x)) ν := by
  have h2 : AEStronglyMeasurable (fun x => exp ((s - c) * l x)) ν :=
    (Complex.measurable_exp.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp hl))).aestronglyMeasurable
  refine (h.mul h2).congr (Eventually.of_forall fun x => ?_)
  show f x * exp (c * l x) * exp ((s - c) * l x) = f x * exp (s * l x)
  rw [mul_assoc, ← Complex.exp_add]; congr 2; ring

theorem bd {ν : Measure X} {f : X → ℂ} {l : X → ℝ} (hl : Measurable l) (c : ℝ) (s : ℂ)
    (h : Integrable (fun x => f x * exp ((c : ℂ) * l x)) ν) (hs : ∀ᵐ x ∂ν, s.re * l x ≤ c * l x) :
    Integrable (fun x => f x * exp (s * l x)) ν ∧
      ‖ExponentialIntegralTransform ν f l s‖ ≤ ∫ x, ‖f x * exp ((c : ℂ) * l x)‖ ∂ν := by
  have hle : ∀ᵐ x ∂ν, ‖f x * exp (s * l x)‖ ≤ ‖f x * exp ((c : ℂ) * l x)‖ := by
    filter_upwards [hs] with x hx
    rw [norm_e, norm_e]; simp only [ofReal_re]; gcongr
  have hi : Integrable (fun x => f x * exp (s * l x)) ν := h.mono (aestronglyMeasurable_mul_exp_change hl c s h.1) hle
  exact ⟨hi, (norm_integral_le_integral_norm _).trans (integral_mono_ae hi.norm h.norm hle)⟩

theorem dif {ν : Measure X} {f : X → ℂ} {l : X → ℝ} (hl : Measurable l)
    (h : ∀ c : ℝ, Integrable (fun x => f x * exp ((c : ℂ) * l x)) ν) :
    Differentiable ℂ (ExponentialIntegralTransform ν f l) := by
  have hf : AEStronglyMeasurable f ν := by
    have := aestronglyMeasurable_mul_exp_change hl ((0 : ℝ) : ℂ) 0 (h 0).1
    simpa using this
  intro s
  have hfin : ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (Real.exp ((|s.re| + 1 + 1) * |l x|)) ∂ν < ⊤ := by
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = |s.re| + 1 + 1 := ⟨_, rfl⟩
    rw [← hT]
    calc ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (Real.exp (T * |l x|)) ∂ν
        ≤ ∫⁻ x, (‖f x * exp ((T : ℂ) * l x)‖ₑ + ‖f x * exp (((-T : ℝ) : ℂ) * l x)‖ₑ) ∂ν := by
          apply lintegral_mono; intro x
          show _ ≤ ‖f x * exp ((T : ℂ) * l x)‖ₑ + ‖f x * exp (((-T : ℝ) : ℂ) * l x)‖ₑ
          rw [enorm_e, enorm_e]; simp only [ofReal_re]
          rcases le_total 0 (l x) with h0 | h0
          · rw [abs_of_nonneg h0]; exact le_self_add
          · rw [abs_of_nonpos h0, mul_neg, ← neg_mul]; exact le_add_self
      _ = ∫⁻ x, ‖f x * exp ((T : ℂ) * l x)‖ₑ ∂ν + ∫⁻ x, ‖f x * exp (((-T : ℝ) : ℂ) * l x)‖ₑ ∂ν :=
          lintegral_add_left' (h T).1.enorm _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨(h T).2, (h (-T)).2⟩
  have h1 := (L_b78.hol ν f l (|s.re| + 1) hf hl hfin).1
  have ho : IsOpen {z : ℂ | |z.re| < |s.re| + 1} :=
    isOpen_lt (continuous_abs.comp continuous_re) continuous_const
  have hm : s ∈ {z : ℂ | |z.re| < |s.re| + 1} := by simp
  exact (h1 s hm).differentiableAt (ho.mem_nhds hm)

theorem tendsto_transform_zero_of_ae_neg {ν : Measure X} {f : X → ℂ} {l : X → ℝ} (hl : Measurable l) (c : ℝ)
    (h : Integrable (fun x => f x * exp ((c : ℂ) * l x)) ν) (hn : ∀ᵐ x ∂ν, l x < 0) :
    Tendsto (fun n : ℕ => ExponentialIntegralTransform ν f l ((c : ℂ) + n)) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun (n : ℕ) x => f x * exp (((c : ℂ) + n) * l x)) (f := fun _ => (0 : ℂ))
    (fun x => ‖f x * exp ((c : ℂ) * l x)‖) (fun n => aestronglyMeasurable_mul_exp_change hl c _ h.1) h.norm
    (fun n => by
      filter_upwards [hn] with x hx
      rw [norm_e, norm_e]; simp only [add_re, ofReal_re, natCast_re]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    (by
      filter_upwards [hn] with x hx
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : ∀ n : ℕ, ‖f x * exp (((c : ℂ) + n) * l x)‖
          = ‖f x‖ * Real.exp (c * l x) * (Real.exp (l x)) ^ n := by
        intro n
        rw [norm_e]; simp only [add_re, ofReal_re, natCast_re]
        rw [add_mul, Real.exp_add, ← Real.exp_nat_mul, mul_assoc]
      simp only [h1]
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (l x)).le
        (Real.exp_lt_one_iff.2 hx)).const_mul (‖f x‖ * Real.exp (c * l x))
      simpa using this)
  simpa [ExponentialIntegralTransform] using this

theorem split {μ : Measure X} {f : X → ℂ} {l : X → ℝ} {S : Set X} (hS : MeasurableSet S) (s : ℂ)
    (h : Integrable (fun x => f x * exp (s * l x)) μ) :
    ExponentialIntegralTransform μ f l s = ExponentialIntegralTransform (μ.restrict S) f l s + ExponentialIntegralTransform (μ.restrict Sᶜ) f l s :=
  (integral_add_compl hS h).symm

theorem psub {ν : Measure X} {f g : X → ℂ} {l : X → ℝ} (s : ℂ)
    (hf : Integrable (fun x => f x * exp (s * l x)) ν)
    (hg : Integrable (fun x => g x * exp (s * l x)) ν) :
    Integrable (fun x => (f x - g x) * exp (s * l x)) ν ∧
    ∫ x, (f x - g x) * exp (s * l x) ∂ν = ExponentialIntegralTransform ν f l s - ExponentialIntegralTransform ν g l s := by
  simp only [sub_mul]
  exact ⟨hf.sub hg, integral_sub hf hg⟩

end GeneralLinearForms.Proofs₂.MellinInversionPair
