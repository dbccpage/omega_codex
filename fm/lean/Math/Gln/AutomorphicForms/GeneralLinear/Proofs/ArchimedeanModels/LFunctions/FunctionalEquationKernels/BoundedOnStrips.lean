import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.EntireIntegrals
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms

open Filter Complex MeasureTheory Set Metric
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation

variable {X : Type} [MeasurableSpace X]

theorem boundedOnStrips_integral_mul_exp (α : Measure X) (F : X → ℂ) (hF : Integrable F α) (L : X → ℝ) (hL : Measurable L) (B : ℝ)
    (hB : ∀ x, F x ≠ 0 → |L x| ≤ B) : IsEntireBoundedInStrips fun s => ∫ x, F x * exp (s * L x) ∂α := by
  set L' : X → ℝ := fun x => if |L x| ≤ B then L x else 0 with hL'
  have hm : Measurable L' := Measurable.ite (measurableSet_le hL.abs measurable_const) hL measurable_const
  have hb : ∀ x, |L' x| ≤ |B| := fun x => by
    simp only [hL']; split_ifs with h
    · exact h.trans (le_abs_self B)
    · simp
  have he : (fun s : ℂ => ∫ x, F x * exp (s * L x) ∂α) = fun s => ∫ x, F x * exp (s * L' x) ∂α := by
    funext s
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h : F x = 0
    · simp [h]
    · simp [hL', hB x h]
  have hn : ∀ (x : X) (s : ℂ), ‖exp (s * L' x)‖ ≤ Real.exp (|s.re| * |B|) := fun x s => by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (s * (L' x : ℂ)).re = s.re * L' x := by simp
    rw [this]
    calc s.re * L' x ≤ |s.re * L' x| := le_abs_self _
      _ = |s.re| * |L' x| := abs_mul _ _
      _ ≤ |s.re| * |B| := mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
  have hms : ∀ s : ℂ, AEStronglyMeasurable (fun x => exp (s * L' x)) α := fun s =>
    (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp hm))).aestronglyMeasurable
  rw [he]
  refine ⟨fun s₀ => ?_, fun a b => ?_⟩
  · have H : Hyp α F (fun x s => exp (s * L' x)) (fun _ => Real.exp ((‖s₀‖ + 1) * |B|)) s₀ 1 :=
      { d := fun x => (differentiable_id.mul_const _).cexp
        m := hms
        wm := hF.1
        b := fun x s hs => (hn x s).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
          ((Complex.abs_re_le_norm s).trans (by
            calc ‖s‖ = ‖s₀ + (s - s₀)‖ := by ring_nf
              _ ≤ ‖s₀‖ + ‖s - s₀‖ := norm_add_le _ _
              _ ≤ ‖s₀‖ + 1 := by linarith)) (abs_nonneg _)))
        i := hF.norm.mul_const _
        r0 := one_pos }
    exact (H.hd (mem_ball_self (by norm_num))).differentiableAt
  · refine ⟨(∫ x, ‖F x‖ ∂α) * Real.exp (max |a| |b| * |B|), fun s ha hb' => ?_⟩
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hF.norm.mul_const _) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((hn x s).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))) (norm_nonneg _)
    exact abs_le_max_abs_abs ha hb'

theorem boundedOnStrips_mul {E E' : ℂ → ℂ} (h : IsEntireBoundedInStrips E) (h' : IsEntireBoundedInStrips E') : IsEntireBoundedInStrips fun s => E s * E' s := by
  refine ⟨h.1.mul h'.1, fun a b => ?_⟩
  obtain ⟨C, hC⟩ := h.2 a b
  obtain ⟨C', hC'⟩ := h'.2 a b
  refine ⟨C * C', fun s ha hb => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC s ha hb) (hC' s ha hb) (norm_nonneg _) ((norm_nonneg _).trans (hC s ha hb))

theorem GS_exp_sq_mul_of_boundedOnStrips {E : ℂ → ℂ} (h : IsEntireBoundedInStrips E) : IsEntireGaussianDecay fun s => exp (s ^ 2) * E s := by
  refine ⟨((differentiable_id.pow 2).cexp).mul h.1, fun a b => ?_⟩
  obtain ⟨C, hC⟩ := h.2 a b
  refine ⟨Real.exp (max |a| |b| ^ 2) * C, fun s ha hb => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC s ha hb)
  rw [norm_mul, Complex.norm_exp]
  have e : (s ^ 2).re = s.re ^ 2 - s.im ^ 2 := by simp [sq, Complex.mul_re]
  have h1 : s.re ^ 2 ≤ max |a| |b| ^ 2 := by
    rw [← sq_abs s.re]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_max_abs_abs ha hb) 2
  calc Real.exp (s ^ 2).re * ‖E s‖ ≤ (Real.exp (max |a| |b| ^ 2) * Real.exp (-s.im ^ 2 / 2)) * C := by
        refine mul_le_mul ?_ (hC s ha hb) (norm_nonneg _) (by positivity)
        rw [← Real.exp_add, e]
        apply Real.exp_le_exp.2
        nlinarith [sq_nonneg s.im]
    _ = _ := by ring

theorem interp (α : Measure X) (u : X → ℂ) (m : X → ℝ) (hm : Measurable m) (h0 : ∀ x, 0 < m x) (t₁ t t₂ : ℝ) (h₁ : t₁ ≤ t) (h₂ : t ≤ t₂)
    (i₁ : Integrable (fun x => u x * (m x ^ t₁ : ℝ)) α) (i₂ : Integrable (fun x => u x * (m x ^ t₂ : ℝ)) α) :
    Integrable (fun x => u x * (m x ^ t : ℝ)) α := by
  have e : (fun x => u x * ((m x ^ t : ℝ) : ℂ)) = fun x => (u x * (m x ^ t₁ : ℝ)) * ((m x ^ (t - t₁) : ℝ) : ℂ) := by
    funext x
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (h0 x)]; congr 3; ring
  refine (i₁.norm.add i₂.norm).mono' ?_ (Eventually.of_forall fun x => ?_)
  · rw [e]
    exact i₁.1.mul (Complex.measurable_ofReal.comp (hm.pow_const _)).aestronglyMeasurable
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (h0 x) _), Pi.add_apply]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases le_total 1 (m x) with h | h
    · exact (Real.rpow_le_rpow_of_exponent_le h h₂).trans (le_add_of_nonneg_left (Real.rpow_pos_of_pos (h0 x) _).le)
    · exact (Real.rpow_le_rpow_of_exponent_ge (h0 x) h h₁).trans (le_add_of_nonneg_right (Real.rpow_pos_of_pos (h0 x) _).le)

end GeneralLinearForms.Proofs₂.ClosedTranslateSpanLemmas
