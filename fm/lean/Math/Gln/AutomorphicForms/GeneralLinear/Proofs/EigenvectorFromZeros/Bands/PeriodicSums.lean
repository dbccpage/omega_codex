import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Bands.Tiling

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BandIntegrals

variable {X : Type} [MeasurableSpace X] (μ : Measure X) (l : X → ℝ) (F : X → ℂ) (w : ℝ) (g : ℂ)

theorem integrable_mul_exp_neg_mul (hl : Measurable l) (hF : ∀ σ : ℝ, Integrable (fun x => F x * exp (σ * l x)) μ) (y : ℂ) :
    Integrable (fun x => F x * exp (-y * l x)) μ := by
  refine (hF (-y.re)).mono ((F_int μ l F hF).aestronglyMeasurable.mul (by
    apply Measurable.aestronglyMeasurable; fun_prop)) (Eventually.of_forall fun x => le_of_eq ?_)
  simp [Complex.norm_exp]

theorem band_periodic_sum (hper : GodementJacquet.St_per) (hl : Measurable l) (hw : 0 < w) (hg : g ≠ 0)
    (hF : ∀ σ : ℝ, Integrable (fun x => F x * exp (σ * l x)) μ)
    (hz : ∀ y : ℂ, exp (y * w) * g = 1 → ∫ x, F x * exp (-y * l x) ∂μ = 0) (a b : ℝ) :
    HasSum (fun n : ℤ => g ^ n * ∫ x in {x | l x ∈ Set.Icc (a + n * w) (b + n * w)}, F x ∂μ) 0 := by
  have S := hasSum_band_integral μ l F w g hl hw hg hF
  have ml : Measurable fun p : ℤ × X => l p.2 - p.1 * w :=
    (hl.comp measurable_snd).sub ((Measurable.of_discrete.comp measurable_fst).mul_const w)
  have key := hper (ℤ × X) (nu μ) (fun p => l p.2 - p.1 * w) (fun p => g ^ p.1 * F p.2) w g⁻¹ ml hw (inv_ne_zero hg)
    (fun a b => (S (Set.Icc a b) measurableSet_Icc a b subset_rfl).1) ?_ ?_ a b
  · have C := (S (Set.Icc a b) measurableSet_Icc a b subset_rfl).2
    rw [key] at C
    convert C using 5 with n
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · intro a b
    have A := (S (Set.Ico (a + w) (b + w)) measurableSet_Ico (a + w) (b + w) Set.Ico_subset_Icc_self).2
    have B := (S (Set.Ico a b) measurableSet_Ico a b Set.Ico_subset_Icc_self).2
    have B' : HasSum (fun n : ℤ => g⁻¹ * (g ^ (n + 1) * ∫ x in {x | l x - ((n + 1 : ℤ) : ℝ) * w ∈ Set.Ico a b}, F x ∂μ)) _ :=
      ((Equiv.addRight (1 : ℤ)).hasSum_iff.2 B).mul_left g⁻¹
    refine A.unique ?_
    have E : (fun n : ℤ => g ^ n * ∫ x in {x | l x - n * w ∈ Set.Ico (a + w) (b + w)}, F x ∂μ) =
        fun n : ℤ => g⁻¹ * (g ^ (n + 1) * ∫ x in {x | l x - ((n + 1 : ℤ) : ℝ) * w ∈ Set.Ico a b}, F x ∂μ) := ?_
    · rw [E]; exact B'
    funext n
    have : {x | l x - n * w ∈ Set.Ico (a + w) (b + w)} = {x | l x - ((n + 1 : ℤ) : ℝ) * w ∈ Set.Ico a b} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Ico]
      push_cast
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [this, zpow_add_one₀ hg]
    field_simp
  · intro y hy
    have A := (hasSum_band_integral_exp μ l F w g hl hw hg hF (Set.Ico 0 w) measurableSet_Ico w
      (fun u hu => abs_le.2 ⟨by linarith [hu.1], hu.2.le⟩) (-y)).2
    have T := tile μ l w hl hw (fun x => F x * exp (-y * l x)) (integrable_mul_exp_neg_mul μ l F hl hF y)
    rw [hz y (by rw [hy, inv_mul_cancel₀ hg])] at T
    refine A.unique ?_
    convert T using 4 with n x
    have : -y * ((l x - n * w : ℝ) : ℂ) = -y * l x + n * (y * w) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul, hy, _root_.inv_zpow]
    have := zpow_ne_zero n hg
    field_simp

end GeneralLinearForms.Proofs₂.BandIntegrals
