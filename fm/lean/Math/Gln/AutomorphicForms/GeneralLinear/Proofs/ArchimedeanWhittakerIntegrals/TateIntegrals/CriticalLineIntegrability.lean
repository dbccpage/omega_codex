import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateKernelFunctionalEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

def ex (k : 𝕜ˣ → ℂ) (t : 𝕜) : ℂ := (if h : t = 0 then 0 else k (Units.mk0 t h)) / md t

theorem meas_cc : Measurable (cc : 𝕜 → ℂ) := by
  have : Continuous (cc : 𝕜 → ℂ) := by unfold cc; fun_prop
  exact this.measurable

theorem measurable_modulus : Measurable (md : 𝕜 → ℝ) := by
  have : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop
  exact this.measurable

theorem meas_ex (Ψ : 𝕜 → ℂ) (hΨ : Measurable Ψ) (j : ℤ) (z : ℝ → ℂ) (hz : Measurable z) :
    Measurable fun p : 𝕜 × ℝ => ex (fun t => Ψ t.val * ch (j, z p.2) t) p.1 := by
  have he : (fun p : 𝕜 × ℝ => ex (fun t => Ψ t.val * ch (j, z p.2) t) p.1) = fun p : 𝕜 × ℝ =>
      (if p.1 = 0 then 0 else Ψ p.1 * ((cc p.1 / ‖p.1‖) ^ j * exp (z p.2 * Real.log (md p.1)))) / md p.1 := by
    funext p
    by_cases h : p.1 = 0
    · simp [ex, h]
    · simp [ex, h, ch]
  rw [he]
  have h1 : Measurable fun p : 𝕜 × ℝ => cc p.1 := meas_cc.comp measurable_fst
  have h2 : Measurable fun p : 𝕜 × ℝ => md p.1 := measurable_modulus.comp measurable_fst
  have h3 : Measurable fun p : 𝕜 × ℝ => Ψ p.1 := hΨ.comp measurable_fst
  have h4 : Measurable fun p : 𝕜 × ℝ => z p.2 := hz.comp measurable_snd
  have h5 : Measurable fun p : 𝕜 × ℝ => ((‖p.1‖ : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_norm.comp measurable_fst)
  have h6 : Measurable fun p : 𝕜 × ℝ => ((Real.log (md p.1) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_log.comp h2)
  refine Measurable.div (Measurable.ite ?_ measurable_const ?_) (Complex.measurable_ofReal.comp h2)
  · exact measurable_fst (measurableSet_singleton (0 : 𝕜))
  · exact h3.mul (((h1.div h5).pow_const j).mul (Complex.measurable_exp.comp (h4.mul h6)))

theorem fubini_tate_integral_character_integral_swap (μ : Measure 𝕜) [SFinite μ] (Ψ : 𝕜 → ℂ) (hΨ : Measurable Ψ) (G : ℝ → ℂ) (hG : Integrable G)
    (j : ℤ) (z : ℝ → ℂ) (hz : Measurable z) (ρ : ℝ) (hzr : ∀ y, (z y).re = ρ)
    (hn : ∀ (x : CharacterEntry) (t : 𝕜ˣ), ‖ch x t‖ = md t.val ^ x.2.re)
    (hI : IUc μ fun t => Ψ t.val * ch (j, (ρ : ℂ)) t) :
    UnitsIntegral μ (fun t => Ψ t.val * ∫ y, G y * ch (j, z y) t) = ∫ y, G y * Z1 μ Ψ (j, z y) := by
  let F : 𝕜 → ℝ → ℂ := fun t y => G y * ex (fun t => Ψ t.val * ch (j, z y) t) t
  have hL : UnitsIntegral μ (fun t => Ψ t.val * ∫ y, G y * ch (j, z y) t) = ∫ t, (∫ y, F t y) ∂μ := by
    unfold UnitsIntegral
    congr 1
    funext t
    by_cases h : t = 0
    · simp [F, ex, h]
    · simp only [F, ex, h, dif_neg, not_false_iff]
      rw [← integral_const_mul, ← integral_div]
      congr 1
      funext y
      ring
  have hR : ∫ y, G y * Z1 μ Ψ (j, z y) = ∫ y, ∫ t, F t y ∂μ := by
    congr 1
    funext y
    exact (integral_const_mul (G y) _).symm
  have hint : Integrable (Function.uncurry F) (μ.prod volume) := by
    have hmaj : Integrable (fun p : 𝕜 × ℝ => ex (fun t => Ψ t.val * ch (j, (ρ : ℂ)) t) p.1 * G p.2)
        (μ.prod volume) := Integrable.mul_prod hI hG
    refine hmaj.mono ?_ ?_
    · exact (hG.aestronglyMeasurable.comp_snd).mul (meas_ex Ψ hΨ j z hz).aestronglyMeasurable
    · refine Filter.Eventually.of_forall ?_
      rintro ⟨t, y⟩
      refine le_of_eq ?_
      by_cases h : t = 0
      · simp [F, ex, h]
      · simp only [Function.uncurry, F, ex, h, dif_neg, not_false_iff, norm_mul, norm_div, hn, hzr,
          Complex.ofReal_re]
        ring
  rw [hL, hR, integral_integral_swap hint]

theorem integrable_critical_line_of_gaussian_bound (E : ℂ → ℂ) (hE : Continuous E) (C : ℝ)
    (hC : ∀ y : ℝ, ‖E (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ C * Real.exp (-y ^ 2 / 2)) (c : ℂ) (l : ℝ) :
    Integrable fun y : ℝ => E (((1 / 2 : ℝ) : ℂ) + y * I) * (c * exp ((((1 / 2 : ℝ) : ℂ) + y * I) * l)) := by
  have hg : Integrable fun y : ℝ => C * Real.exp (-y ^ 2 / 2) * (‖c‖ * Real.exp (l / 2)) := by
    have := ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C).mul_const
      (‖c‖ * Real.exp (l / 2))
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only
    congr 3
    ring
  refine hg.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact (by fun_prop : Continuous fun y : ℝ =>
      E (((1 / 2 : ℝ) : ℂ) + y * I) * (c * exp ((((1 / 2 : ℝ) : ℂ) + y * I) * l))).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_exp]
    have : ((((1 / 2 : ℝ) : ℂ) + y * I) * l).re = l / 2 := by simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (hC y) (by positivity)

end GeneralLinearForms.Proofs₂.TateKernelFunctionalEquation
