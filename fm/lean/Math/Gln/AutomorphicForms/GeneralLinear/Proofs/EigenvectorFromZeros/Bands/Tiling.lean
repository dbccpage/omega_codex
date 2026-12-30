import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Bands.DominatedSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BandIntegrals

variable {X : Type} [MeasurableSpace X] (μ : Measure X) (l : X → ℝ) (F : X → ℂ) (w : ℝ) (g : ℂ)

theorem hasSum_band_integral_exp (hl : Measurable l) (hw : 0 < w) (hg : g ≠ 0)
    (hF : ∀ σ : ℝ, Integrable (fun x => F x * exp (σ * l x)) μ) (J : Set ℝ) (hJ : MeasurableSet J) (M : ℝ)
    (hM : ∀ u ∈ J, |u| ≤ M) (z : ℂ) :
    IntegrableOn (fun p : ℤ × X => g ^ p.1 * F p.2 * exp (z * (l p.2 - p.1 * w : ℝ))) {p | l p.2 - p.1 * w ∈ J} (nu μ) ∧
    HasSum (fun n : ℤ => ∫ x in {x | l x - n * w ∈ J}, g ^ n * F x * exp (z * (l x - n * w : ℝ)) ∂μ)
      (∫ p in {p : ℤ × X | l p.2 - p.1 * w ∈ J}, g ^ p.1 * F p.2 * exp (z * (l p.2 - p.1 * w : ℝ)) ∂nu μ) := by
  have ml : Measurable fun p : ℤ × X => l p.2 - p.1 * w :=
    (hl.comp measurable_snd).sub ((Measurable.of_discrete.comp measurable_fst).mul_const w)
  have mS : MeasurableSet {p : ℤ × X | l p.2 - p.1 * w ∈ J} := ml hJ
  have mn : ∀ n : ℤ, MeasurableSet {x | l x - n * w ∈ J} := fun n => (hl.sub_const _) hJ
  have := dom μ l F w ‖g‖ M hl hw (norm_pos_iff.2 hg) hF (Real.exp (|z.re| * M))
    (Set.indicator {p : ℤ × X | l p.2 - p.1 * w ∈ J} fun p => g ^ p.1 * F p.2 * exp (z * (l p.2 - p.1 * w : ℝ)))
    (fun n => by
      have : AEStronglyMeasurable (fun x => g ^ n * F x * exp (z * (l x - n * w : ℝ))) μ :=
        ((F_int μ l F hF).aestronglyMeasurable.const_mul _).mul (by
          apply Measurable.aestronglyMeasurable; fun_prop)
      exact this.indicator (mn n))
    (fun n x => by
      simp only [D, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases h : l x - n * w ∈ J
      · rw [if_pos h, if_pos (hM _ h), norm_mul, norm_mul, norm_zpow, Complex.norm_exp, mul_comm]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
        simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        calc z.re * (l x - n * w) ≤ |z.re * (l x - n * w)| := le_abs_self _
          _ = |z.re| * |l x - n * w| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hM _ h) (abs_nonneg _)
      · rw [if_neg h, norm_zero]
        exact mul_nonneg (Real.exp_pos _).le (by split_ifs <;> positivity))
  refine ⟨(integrable_indicator_iff mS).1 this.1, ?_⟩
  have h2 := this.2
  rw [integral_indicator mS] at h2
  convert h2 using 2 with n
  exact (integral_indicator (mn n)).symm

theorem hasSum_band_integral (hl : Measurable l) (hw : 0 < w) (hg : g ≠ 0)
    (hF : ∀ σ : ℝ, Integrable (fun x => F x * exp (σ * l x)) μ) (J : Set ℝ) (hJ : MeasurableSet J) (a b : ℝ)
    (hM : J ⊆ Set.Icc a b) :
    IntegrableOn (fun p : ℤ × X => g ^ p.1 * F p.2) {p | l p.2 - p.1 * w ∈ J} (nu μ) ∧
    HasSum (fun n : ℤ => g ^ n * ∫ x in {x | l x - n * w ∈ J}, F x ∂μ)
      (∫ p in {p : ℤ × X | l p.2 - p.1 * w ∈ J}, g ^ p.1 * F p.2 ∂nu μ) := by
  have := hasSum_band_integral_exp μ l F w g hl hw hg hF J hJ (max |a| |b|) (fun u hu => abs_le_max_abs_abs (hM hu).1 (hM hu).2) 0
  simpa only [zero_mul, exp_zero, mul_one, integral_const_mul] using this

theorem tile (hl : Measurable l) (hw : 0 < w) (H : X → ℂ) (hH : Integrable H μ) :
    HasSum (fun n : ℤ => ∫ x in {x | l x - n * w ∈ Set.Ico 0 w}, H x ∂μ) (∫ x, H x ∂μ) := by
  have mn : ∀ n : ℤ, MeasurableSet {x | l x - n * w ∈ Set.Ico 0 w} := fun n => (hl.sub_const _) measurableSet_Ico
  have un : (⋃ n : ℤ, {x | l x - n * w ∈ Set.Ico 0 w}) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨⌊l x / w⌋, ?_⟩
    have h1 := Int.floor_le (l x / w)
    have h2 := Int.lt_floor_add_one (l x / w)
    rw [le_div_iff₀ hw] at h1
    rw [div_lt_iff₀ hw] at h2
    exact ⟨by linarith, by linarith⟩
  have dj : Pairwise (Function.onFun Disjoint fun n : ℤ => {x | l x - n * w ∈ Set.Ico 0 w}) := by
    intro n k hnk
    refine Set.disjoint_left.2 fun x hn hk => hnk ?_
    have a1 : (n : ℝ) * w < (k + 1) * w := by have := hn.1; have := hk.2; linarith
    have a2 : (k : ℝ) * w < (n + 1) * w := by have := hn.2; have := hk.1; linarith
    have b1 : (n : ℝ) < k + 1 := lt_of_mul_lt_mul_right a1 hw.le
    have b2 : (k : ℝ) < n + 1 := lt_of_mul_lt_mul_right a2 hw.le
    have c1 : n < k + 1 := by exact_mod_cast b1
    have c2 : k < n + 1 := by exact_mod_cast b2
    omega
  have := hasSum_integral_iUnion (μ := μ) (f := H) mn dj (by rw [un]; exact hH.integrableOn)
  rwa [un, Measure.restrict_univ] at this

end GeneralLinearForms.Proofs₂.BandIntegrals
