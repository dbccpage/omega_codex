import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion

open MeasureTheory Complex
open scoped ENNReal NNReal ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierUniqueness

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {l : X → ℝ}

lemma norm_e (t y : ℝ) : ‖exp (↑t * ↑y * I)‖ = 1 := by
  rw [← ofReal_mul]; exact norm_exp_ofReal_mul_I _

lemma meas_e (hl : Measurable l) (t : ℝ) : Measurable fun x => exp (↑t * ↑(l x) * I) :=
  Complex.measurable_exp.comp ((measurable_const.mul (Complex.measurable_ofReal.comp hl)).mul
    measurable_const)

lemma fin_wd {p : X → ℝ≥0} (hpi : Integrable (fun x => (p x : ℝ)) μ) :
    IsFiniteMeasure (μ.withDensity fun x => (p x : ℝ≥0∞)) := by
  have h1 := isFiniteMeasure_withDensity_ofReal hpi.2
  simpa using h1

lemma map_eq (hl : Measurable l) {p q : X → ℝ≥0} (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hpi : Integrable (fun x => (p x : ℝ)) μ) (hqi : Integrable (fun x => (q x : ℝ)) μ)
    (h : ∀ t : ℝ, ∫ x, ((p x : ℝ) : ℂ) * exp (↑t * ↑(l x) * I) ∂μ
      = ∫ x, ((q x : ℝ) : ℂ) * exp (↑t * ↑(l x) * I) ∂μ) :
    (μ.withDensity fun x => (p x : ℝ≥0∞)).map l = (μ.withDensity fun x => (q x : ℝ≥0∞)).map l := by
  have := fin_wd hpi
  have := fin_wd hqi
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hl.aemeasurable (Continuous.aestronglyMeasurable (by continuity)),
    integral_map hl.aemeasurable (Continuous.aestronglyMeasurable (by continuity)),
    integral_withDensity_eq_integral_smul₀ hp, integral_withDensity_eq_integral_smul₀ hq]
  simpa [NNReal.smul_def, Complex.real_smul] using h t

lemma transfer (hl : Measurable l) {p q : X → ℝ≥0} (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hm : (μ.withDensity fun x => (p x : ℝ≥0∞)).map l = (μ.withDensity fun x => (q x : ℝ≥0∞)).map l)
    {g : ℝ → ℂ} (hg : Measurable g) :
    ∫ x, ((p x : ℝ) : ℂ) * g (l x) ∂μ = ∫ x, ((q x : ℝ) : ℂ) * g (l x) ∂μ := by
  have h1 : ∫ y, g y ∂((μ.withDensity fun x => (p x : ℝ≥0∞)).map l)
      = ∫ y, g y ∂((μ.withDensity fun x => (q x : ℝ≥0∞)).map l) := by rw [hm]
  rw [integral_map hl.aemeasurable hg.aestronglyMeasurable,
    integral_map hl.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul₀ hp, integral_withDensity_eq_integral_smul₀ hq] at h1
  simpa [NNReal.smul_def, Complex.real_smul] using h1

lemma real_case (hl : Measurable l) {h : X → ℝ} (hh : Integrable h μ)
    (h0 : ∀ t : ℝ, ∫ x, ((h x : ℝ) : ℂ) * exp (↑t * ↑(l x) * I) ∂μ = 0)
    {g : ℝ → ℂ} (hg : Measurable g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    ∫ x, ((h x : ℝ) : ℂ) * g (l x) ∂μ = 0 := by
  obtain ⟨p, hpdef⟩ : ∃ p : X → ℝ≥0, p = fun x => (h x).toNNReal := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q : X → ℝ≥0, q = fun x => (-h x).toNNReal := ⟨_, rfl⟩
  have hpt : ∀ x, ((p x : ℝ) : ℂ) - ((q x : ℝ) : ℂ) = ((h x : ℝ) : ℂ) := by
    intro x
    rw [← ofReal_sub]
    congr 1
    simp only [hpdef, hqdef, Real.coe_toNNReal']
    exact max_zero_sub_eq_self (h x)
  have hp : AEMeasurable p μ := hpdef ▸ hh.aemeasurable.real_toNNReal
  have hq : AEMeasurable q μ := hqdef ▸ hh.aemeasurable.neg.real_toNNReal
  have hpi : Integrable (fun x => (p x : ℝ)) μ := by
    simpa [hpdef, Real.coe_toNNReal'] using hh.pos_part
  have hqi : Integrable (fun x => (q x : ℝ)) μ := by
    simpa [hqdef, Real.coe_toNNReal'] using hh.neg.pos_part
  have hpc : Integrable (fun x => ((p x : ℝ) : ℂ)) μ := hpi.ofReal
  have hqc : Integrable (fun x => ((q x : ℝ) : ℂ)) μ := hqi.ofReal
  have hsplit : ∀ F : X → ℂ, AEStronglyMeasurable F μ → ∀ c : ℝ, (∀ x, ‖F x‖ ≤ c) →
      ∫ x, ((h x : ℝ) : ℂ) * F x ∂μ
        = ∫ x, ((p x : ℝ) : ℂ) * F x ∂μ - ∫ x, ((q x : ℝ) : ℂ) * F x ∂μ := by
    intro F hF c hc
    rw [← integral_sub (hpc.mul_bdd hF (Filter.Eventually.of_forall hc))
      (hqc.mul_bdd hF (Filter.Eventually.of_forall hc))]
    congr 1
    funext x
    rw [← sub_mul, hpt]
  have he : ∀ t : ℝ, ∫ x, ((p x : ℝ) : ℂ) * exp (↑t * ↑(l x) * I) ∂μ
      = ∫ x, ((q x : ℝ) : ℂ) * exp (↑t * ↑(l x) * I) ∂μ := by
    intro t
    have hF : AEStronglyMeasurable (fun x => exp (↑t * ↑(l x) * I)) μ :=
      (meas_e hl t).aestronglyMeasurable
    have hb : ∀ x, ‖exp (↑t * ↑(l x) * I)‖ ≤ 1 := fun x => (norm_e t (l x)).le
    have h2 := hsplit _ hF 1 hb
    beta_reduce at h2
    rw [h0 t] at h2
    exact sub_eq_zero.mp h2.symm
  have hm := map_eq hl hp hq hpi hqi he
  have h3 := hsplit (fun x => g (l x)) (hg.comp hl).aestronglyMeasurable C (fun x => hC _)
  beta_reduce at h3
  rw [h3, transfer hl hp hq hm hg, sub_self]

end GeneralLinearForms.Proofs₂.FourierUniqueness
