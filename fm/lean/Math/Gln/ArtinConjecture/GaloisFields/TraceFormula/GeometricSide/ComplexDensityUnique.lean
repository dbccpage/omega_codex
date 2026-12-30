import Gln.ArtinConjecture.GaloisFields.TraceFormula.GeometricSide.RegionInBall
set_option autoImplicit false
set_option linter.unusedVariables false
open Filter Topology Complex MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace ArtinGaloisProofs.GeometricSideMeanSymmetry

section meas
variable {E : Type} [MeasurableSpace E] [TopologicalSpace E] [HasOuterApproxClosed E] [BorelSpace E]

lemma wd_int (ν : Measure E) {φ : E → ℝ} (hφm : Measurable φ) (g : E → ℂ) :
    ∫ t, g t ∂(ν.withDensity fun t => ENNReal.ofReal (φ t)) = ∫ t, ((max (φ t) 0 : ℝ) : ℂ) * g t ∂ν := by
  have e : (fun t => ENNReal.ofReal (φ t)) = fun t => (((φ t).toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
  rw [e, integral_withDensity_eq_integral_smul hφm.real_toNNReal]
  congr 1

def PP (ν ν' : Measure E) (φ ψ : E → ℝ) : Measure E :=
  ν.withDensity (fun t => ENNReal.ofReal (φ t)) + ν'.withDensity (fun t => ENNReal.ofReal (-ψ t))
def CrossDensityMeasure (ν ν' : Measure E) (φ ψ : E → ℝ) : Measure E :=
  ν.withDensity (fun t => ENNReal.ofReal (-φ t)) + ν'.withDensity (fun t => ENNReal.ofReal (ψ t))

variable {ν ν' : Measure E} [IsFiniteMeasure ν] [IsFiniteMeasure ν'] {φ ψ : E → ℝ}

lemma fin_wd {f : E → ℝ} (hf : Integrable f ν) : IsFiniteMeasure (ν.withDensity fun t => ENNReal.ofReal (f t)) :=
  isFiniteMeasure_withDensity_ofReal hf.2

lemma int_bdd {μ : Measure E} [IsFiniteMeasure μ] {G : E → ℂ} (hG : Measurable G) {B : ℝ} (hB : ∀ t, ‖G t‖ ≤ B) :
    Integrable G μ :=
  (integrable_const B).mono' hG.aestronglyMeasurable (ae_of_all _ hB)

lemma key (hφm : Measurable φ) (hψm : Measurable ψ) (hφ : Integrable φ ν) (hψ : Integrable ψ ν')
    (G : E → ℂ) (hG : Measurable G) (B : ℝ) (hB : ∀ t, ‖G t‖ ≤ B) :
    haveI := fin_wd hφ; haveI := fin_wd hψ; haveI := fin_wd (f := fun t => -φ t) hφ.neg; haveI := fin_wd (f := fun t => -ψ t) hψ.neg
    ∫ t, G t ∂(PP ν ν' φ ψ) - ∫ t, G t ∂(CrossDensityMeasure ν ν' φ ψ) = ∫ t, G t * φ t ∂ν - ∫ t, G t * ψ t ∂ν' := by
  haveI := fin_wd hφ; haveI := fin_wd hψ; haveI := fin_wd (f := fun t => -φ t) hφ.neg; haveI := fin_wd (f := fun t => -ψ t) hψ.neg
  unfold PP CrossDensityMeasure
  rw [integral_add_measure (int_bdd hG hB) (int_bdd hG hB), integral_add_measure (int_bdd hG hB) (int_bdd hG hB),
    wd_int _ hφm, wd_int _ (φ := fun t => -ψ t) hψm.neg, wd_int _ (φ := fun t => -φ t) hφm.neg, wd_int _ hψm]
  have hb : ∀ {μ : Measure E} {f : E → ℝ}, Integrable f μ → Integrable (fun t => ((max (f t) 0 : ℝ) : ℂ) * G t) μ :=
    fun {μ f} hf => (hf.pos_part.ofReal (𝕜 := ℂ)).mul_bdd hG.aestronglyMeasurable (ae_of_all _ hB)
  have h1 := integral_sub (hb hφ) (hb hφ.neg)
  have h2 := integral_sub (hb hψ) (hb hψ.neg)
  have e1 : (fun t => ((max (φ t) 0 : ℝ) : ℂ) * G t - ((max ((-φ) t) 0 : ℝ) : ℂ) * G t) = fun t => G t * φ t := by
    funext t; simp only [Pi.neg_apply]
    rw [← sub_mul, ← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self, mul_comm]
  have e2 : (fun t => ((max (ψ t) 0 : ℝ) : ℂ) * G t - ((max ((-ψ) t) 0 : ℝ) : ℂ) * G t) = fun t => G t * ψ t := by
    funext t; simp only [Pi.neg_apply]
    rw [← sub_mul, ← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self, mul_comm]
  rw [e1] at h1; rw [e2] at h2
  simp only [Pi.neg_apply] at h1 h2 ⊢
  rw [h1, h2]; ring

lemma real_meas (hφm : Measurable φ) (hψm : Measurable ψ) (hφ : Integrable φ ν) (hψ : Integrable ψ ν')
    (h : ∀ f : E →ᵇ ℝ, ∫ t, f t * φ t ∂ν = ∫ t, f t * ψ t ∂ν') : PP ν ν' φ ψ = CrossDensityMeasure ν ν' φ ψ := by
  haveI := fin_wd hφ; haveI := fin_wd hψ; haveI := fin_wd (f := fun t => -φ t) hφ.neg; haveI := fin_wd (f := fun t => -ψ t) hψ.neg
  haveI : IsFiniteMeasure (PP ν ν' φ ψ) := by unfold PP; infer_instance
  haveI : IsFiniteMeasure (CrossDensityMeasure ν ν' φ ψ) := by unfold CrossDensityMeasure; infer_instance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have hk := key hφm hψm hφ hψ (fun t => (f t : ℂ)) (Complex.measurable_ofReal.comp f.continuous.measurable) ‖f‖
    fun t => by simpa using f.norm_coe_le_norm t
  rw [integral_complex_ofReal, integral_complex_ofReal] at hk
  have e : ∀ {μ : Measure E} {g : E → ℝ}, ∫ t, (f t : ℂ) * (g t : ℂ) ∂μ = ((∫ t, f t * g t ∂μ : ℝ) : ℂ) := by
    intro μ g; rw [← integral_complex_ofReal]; push_cast; rfl
  rw [e, e, h f, sub_self, sub_eq_zero] at hk
  exact_mod_cast hk

theorem cplx_ext {m : ℕ} {ν ν' : Measure (Fin m → ℝ)} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    {φ ψ : (Fin m → ℝ) → ℂ} (hφm : Measurable φ) (hψm : Measurable ψ) (hφ : Integrable φ ν) (hψ : Integrable ψ ν')
    (h : ∀ F : (Fin m → ℝ) → ℂ, Continuous F → HasCompactSupport F → ∫ t, F t * φ t ∂ν = ∫ t, F t * ψ t ∂ν')
    (G : (Fin m → ℝ) → ℂ) (hG : Measurable G) (hGb : ∃ B, ∀ t, ‖G t‖ ≤ B) :
    ∫ t, G t * φ t ∂ν = ∫ t, G t * ψ t ∂ν' := by
  have hbc : ∀ F : (Fin m → ℝ) → ℂ, Continuous F → ∀ B : ℝ, (∀ t, ‖F t‖ ≤ B) →
      ∫ t, F t * φ t ∂ν = ∫ t, F t * ψ t ∂ν' := by
    intro F hF B hB
    let χ : ℕ → (Fin m → ℝ) → ℂ := fun n t => ((max 0 (min 1 ((n : ℝ) + 1 - ‖t‖)) : ℝ) : ℂ)
    have hχc : ∀ n, Continuous (χ n) := fun n => by
      simp only [χ]; fun_prop
    have hχb : ∀ n t, ‖χ n t‖ ≤ 1 := fun n t => by
      simp only [χ, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    have hχ1 : ∀ t, ∀ᶠ n : ℕ in atTop, χ n t = 1 := fun t => by
      filter_upwards [eventually_ge_atTop ⌈‖t‖⌉₊] with n hn
      have : ‖t‖ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      simp only [χ]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]; simp
    have hcs : ∀ n, HasCompactSupport fun t => F t * χ n t := fun n => by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin m → ℝ) ((n : ℝ) + 1)) fun t ht => ?_
      rw [mem_closedBall_zero_iff, not_le] at ht
      simp only [χ]
      rw [max_eq_left (by linarith [min_le_right (1 : ℝ) ((n : ℝ) + 1 - ‖t‖)])]; simp
    have hlim : ∀ {μ : Measure (Fin m → ℝ)} {g : (Fin m → ℝ) → ℂ}, Measurable g → Integrable g μ →
        Tendsto (fun n : ℕ => ∫ t, (F t * χ n t) * g t ∂μ) atTop (𝓝 (∫ t, F t * g t ∂μ)) := by
      intro μ g hgm hg
      refine tendsto_integral_of_dominated_convergence (fun t => B * ‖g t‖)
        (fun n => ((hF.mul (hχc n)).measurable.mul hgm).aestronglyMeasurable) (hg.norm.const_mul B)
        (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
      · rw [norm_mul, norm_mul]
        have := hχb n t
        have h0 := norm_nonneg (χ n t)
        have hb0 : 0 ≤ B := (norm_nonneg _).trans (hB t)
        calc ‖F t‖ * ‖χ n t‖ * ‖g t‖ ≤ B * 1 * ‖g t‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hB t) this h0 hb0) (norm_nonneg _)
          _ = B * ‖g t‖ := by ring
      · exact tendsto_nhds_of_eventually_eq (by filter_upwards [hχ1 t] with n hn; rw [hn, mul_one])
    refine tendsto_nhds_unique (hlim hφm hφ) ?_
    have := hlim hψm hψ
    refine this.congr fun n => (h _ ((hF.mul (hχc n))) (hcs n)).symm
  have hre : ∀ f : (Fin m → ℝ) →ᵇ ℝ, ∫ t, f t * (φ t).re ∂ν = ∫ t, f t * (ψ t).re ∂ν' := by
    intro f
    have h0 := hbc (fun t => (f t : ℂ)) (Complex.continuous_ofReal.comp f.continuous) ‖f‖
      (fun t => by simpa using f.norm_coe_le_norm t)
    have i1 : Integrable (fun t => (f t : ℂ) * φ t) ν := hφ.bdd_mul (c := ‖f‖)
      (Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable (ae_of_all _ fun t => by simpa using f.norm_coe_le_norm t)
    have i2 : Integrable (fun t => (f t : ℂ) * ψ t) ν' := hψ.bdd_mul (c := ‖f‖)
      (Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable (ae_of_all _ fun t => by simpa using f.norm_coe_le_norm t)
    have := congrArg Complex.re h0
    have e1 : (∫ t, (f t : ℂ) * φ t ∂ν).re = ∫ t, ((f t : ℂ) * φ t).re ∂ν := (integral_re i1).symm
    have e2 : (∫ t, (f t : ℂ) * ψ t ∂ν').re = ∫ t, ((f t : ℂ) * ψ t).re ∂ν' := (integral_re i2).symm
    rw [e1, e2] at this
    simpa [Complex.re_ofReal_mul] using this
  have him : ∀ f : (Fin m → ℝ) →ᵇ ℝ, ∫ t, f t * (φ t).im ∂ν = ∫ t, f t * (ψ t).im ∂ν' := by
    intro f
    have h0 := hbc (fun t => (f t : ℂ)) (Complex.continuous_ofReal.comp f.continuous) ‖f‖
      (fun t => by simpa using f.norm_coe_le_norm t)
    have i1 : Integrable (fun t => (f t : ℂ) * φ t) ν := hφ.bdd_mul (c := ‖f‖)
      (Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable (ae_of_all _ fun t => by simpa using f.norm_coe_le_norm t)
    have i2 : Integrable (fun t => (f t : ℂ) * ψ t) ν' := hψ.bdd_mul (c := ‖f‖)
      (Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable (ae_of_all _ fun t => by simpa using f.norm_coe_le_norm t)
    have := congrArg Complex.im h0
    have e1 : (∫ t, (f t : ℂ) * φ t ∂ν).im = ∫ t, ((f t : ℂ) * φ t).im ∂ν := (integral_im i1).symm
    have e2 : (∫ t, (f t : ℂ) * ψ t ∂ν').im = ∫ t, ((f t : ℂ) * ψ t).im ∂ν' := (integral_im i2).symm
    rw [e1, e2] at this
    simpa [Complex.im_ofReal_mul] using this
  obtain ⟨B, hB⟩ := hGb
  have hrm := real_meas (Complex.measurable_re.comp hφm) (Complex.measurable_re.comp hψm) hφ.re hψ.re hre
  have him' := real_meas (Complex.measurable_im.comp hφm) (Complex.measurable_im.comp hψm) hφ.im hψ.im him
  have k1 := key (Complex.measurable_re.comp hφm) (Complex.measurable_re.comp hψm) hφ.re hψ.re G hG B hB
  have k2 := key (Complex.measurable_im.comp hφm) (Complex.measurable_im.comp hψm) hφ.im hψ.im G hG B hB
  rw [hrm, sub_self] at k1; rw [him', sub_self] at k2
  have ib : ∀ {μ : Measure (Fin m → ℝ)} {g : (Fin m → ℝ) → ℝ}, Integrable g μ →
      Integrable (fun t => G t * (g t : ℂ)) μ := fun {μ g} hg =>
    (hg.ofReal (𝕜 := ℂ)).bdd_mul (c := B) hG.aestronglyMeasurable (ae_of_all _ hB)
  have d : ∀ {μ : Measure (Fin m → ℝ)} {g : (Fin m → ℝ) → ℂ}, Integrable g μ →
      ∫ t, G t * g t ∂μ = ∫ t, G t * ((g t).re : ℂ) ∂μ + (∫ t, G t * ((g t).im : ℂ) ∂μ) * I := by
    intro μ g hg
    have i1 : Integrable (fun t => G t * ((g t).re : ℂ)) μ := ib (g := fun t => (g t).re) hg.re
    have i2 : Integrable (fun t => G t * ((g t).im : ℂ) * I) μ := (ib (g := fun t => (g t).im) hg.im).mul_const _
    rw [← integral_mul_const, ← integral_add i1 i2]
    congr 1; funext t
    conv_lhs => rw [← Complex.re_add_im (g t)]
    ring
  rw [d hφ, d hψ]
  simp only [Function.comp_apply] at k1 k2
  rw [eq_comm, sub_eq_zero] at k1 k2
  rw [k1, k2]
end meas
end ArtinGaloisProofs.GeometricSideMeanSymmetry
