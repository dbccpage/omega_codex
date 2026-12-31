import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.ComplexAnalysis.FourierUniquenessLemmas

open MeasureTheory Complex
open scoped ENNReal NNReal ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierUniqueness

lemma bound_g (σ a b : ℝ) (y : ℝ) :
    ‖Set.indicator (Set.Icc a b) (fun y : ℝ => exp (-(σ : ℂ) * (y : ℂ))) y‖
      ≤ Real.exp (|σ| * (|a| + |b|)) := by
  by_cases hy : y ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hy, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-(σ : ℂ) * (y : ℂ)).re = -σ * y := by simp
    rw [hre]
    have hyab : |y| ≤ |a| + |b| :=
      abs_le.mpr ⟨by linarith [neg_abs_le a, abs_nonneg b, hy.1],
        by linarith [le_abs_self b, abs_nonneg a, hy.2]⟩
    calc -σ * y ≤ |-σ * y| := le_abs_self _
      _ = |σ| * |y| := by rw [abs_mul, abs_neg]
      _ ≤ |σ| * (|a| + |b|) := mul_le_mul_of_nonneg_left hyab (abs_nonneg _)
  · rw [Set.indicator_of_notMem hy, norm_zero]
    positivity

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.FourierLaplaceUniqueness := by
  intro X _ μ l w σ a b hl hw h0
  obtain ⟨f, hfdef⟩ : ∃ f : X → ℂ, f = fun x => w x * exp (↑σ * ↑(l x)) := ⟨_, rfl⟩
  have hfi : Integrable f μ := hfdef ▸ hw
  have hf : ∀ t : ℝ, ∫ x, f x * exp (↑t * ↑(l x) * I) ∂μ = 0 := by
    intro t
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) (h0 t)
    simp only [hfdef]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hF : ∀ t : ℝ, AEStronglyMeasurable (fun x => exp (↑t * ↑(l x) * I)) μ :=
    fun t => (meas_e hl t).aestronglyMeasurable
  have hb : ∀ t : ℝ, ∀ x, ‖exp (↑t * ↑(l x) * I)‖ ≤ 1 := fun t x => (norm_e t (l x)).le
  have hci : Integrable (fun x => conj (f x)) μ :=
    (hfi.re.ofReal.sub (hfi.im.ofReal.mul_const I)).congr
      (ae_of_all _ fun x => by apply Complex.ext <;> simp)
  have hconj : ∀ t : ℝ, ∫ x, conj (f x) * exp (↑t * ↑(l x) * I) ∂μ = 0 := by
    intro t
    have h2 : ∀ x, conj (f x * exp (↑(-t) * ↑(l x) * I)) = conj (f x) * exp (↑t * ↑(l x) * I) := by
      intro x
      rw [map_mul, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, ofReal_neg]
      ring
    calc ∫ x, conj (f x) * exp (↑t * ↑(l x) * I) ∂μ
        = ∫ x, conj (f x * exp (↑(-t) * ↑(l x) * I)) ∂μ := by
          congr 1; funext x; rw [h2]
      _ = conj (∫ x, f x * exp (↑(-t) * ↑(l x) * I) ∂μ) := integral_conj
      _ = 0 := by rw [hf (-t), map_zero]
  have hre : ∀ t : ℝ, ∫ x, (((f x).re : ℝ) : ℂ) * exp (↑t * ↑(l x) * I) ∂μ = 0 := by
    intro t
    have i1 := hfi.mul_bdd (hF t) (ae_of_all _ (hb t))
    have i2 := hci.mul_bdd (hF t) (ae_of_all _ (hb t))
    calc ∫ x, (((f x).re : ℝ) : ℂ) * exp (↑t * ↑(l x) * I) ∂μ
        = ∫ x, (f x * exp (↑t * ↑(l x) * I) + conj (f x) * exp (↑t * ↑(l x) * I)) / 2 ∂μ := by
          congr 1; funext x; rw [re_eq_add_conj]; ring
      _ = 0 := by rw [integral_div, integral_add i1 i2, hf t, hconj t]; simp
  have him : ∀ t : ℝ, ∫ x, (((f x).im : ℝ) : ℂ) * exp (↑t * ↑(l x) * I) ∂μ = 0 := by
    intro t
    have i1 := hfi.mul_bdd (hF t) (ae_of_all _ (hb t))
    have i2 := hci.mul_bdd (hF t) (ae_of_all _ (hb t))
    calc ∫ x, (((f x).im : ℝ) : ℂ) * exp (↑t * ↑(l x) * I) ∂μ
        = ∫ x, (f x * exp (↑t * ↑(l x) * I) - conj (f x) * exp (↑t * ↑(l x) * I)) / (2 * I) ∂μ := by
          congr 1; funext x; rw [im_eq_sub_conj]; ring
      _ = 0 := by rw [integral_div, integral_sub i1 i2, hf t, hconj t]; simp
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℂ, g = Set.indicator (Set.Icc a b) (fun y : ℝ => exp (-(σ : ℂ) * (y : ℂ))) :=
    ⟨_, rfl⟩
  have hg : Measurable g := hgdef ▸
    (Complex.measurable_exp.comp (measurable_const.mul Complex.measurable_ofReal)).indicator
      measurableSet_Icc
  have hC : ∀ y, ‖g y‖ ≤ Real.exp (|σ| * (|a| + |b|)) := fun y => hgdef ▸ bound_g σ a b y
  have hr := real_case (h := fun x => (f x).re) hl hfi.re hre hg hC
  have hi := real_case (h := fun x => (f x).im) hl hfi.im him hg hC
  have ir : Integrable (fun x => (((f x).re : ℝ) : ℂ) * g (l x)) μ :=
    hfi.re.ofReal.mul_bdd (hg.comp hl).aestronglyMeasurable (ae_of_all _ fun x => hC _)
  have ii : Integrable (fun x => I * ((((f x).im : ℝ) : ℂ) * g (l x))) μ :=
    (hfi.im.ofReal.mul_bdd (hg.comp hl).aestronglyMeasurable (ae_of_all _ fun x => hC _)).const_mul I
  have hS : MeasurableSet {x | l x ∈ Set.Icc a b} := hl measurableSet_Icc
  rw [← integral_indicator hS]
  calc ∫ x, Set.indicator {x | l x ∈ Set.Icc a b} w x ∂μ
      = ∫ x, ((((f x).re : ℝ) : ℂ) * g (l x) + I * ((((f x).im : ℝ) : ℂ) * g (l x))) ∂μ := by
        congr 1; funext x
        have hfx : (((f x).re : ℝ) : ℂ) * g (l x) + I * ((((f x).im : ℝ) : ℂ) * g (l x))
            = f x * g (l x) := by
          nth_rewrite 3 [← Complex.re_add_im (f x)]; ring
        rw [hfx, hfdef, hgdef]
        by_cases hx : l x ∈ Set.Icc a b
        · rw [Set.indicator_of_mem (show x ∈ {x | l x ∈ Set.Icc a b} from hx), Set.indicator_of_mem hx,
            mul_assoc, ← Complex.exp_add, show (↑σ * ↑(l x) + -↑σ * ↑(l x) : ℂ) = 0 by ring,
            Complex.exp_zero, mul_one]
        · rw [Set.indicator_of_notMem (show x ∉ {x | l x ∈ Set.Icc a b} from hx),
            Set.indicator_of_notMem hx, mul_zero]
    _ = 0 := by rw [integral_add ir ii, integral_const_mul, hr, hi]; simp

end GeneralLinearForms.Proofs₂.FourierUniqueness
