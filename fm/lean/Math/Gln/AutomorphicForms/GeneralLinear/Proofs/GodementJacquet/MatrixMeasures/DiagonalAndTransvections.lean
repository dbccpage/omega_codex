import Mathlib

open MeasureTheory Matrix Set
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.GodementJacquet.LocalFieldLinearChange

variable {K : Type} [NormedField K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

theorem cont_mulVec {ι : Type} [Fintype ι] (M : Matrix ι ι K) : Continuous (fun x : ι → K => M *ᵥ x) :=
  Continuous.matrix_mulVec continuous_const continuous_id

theorem diag_map {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure K) [SigmaFinite μ]
    (hs : ∀ a : K, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ) {D : ι → K} (h : det (diagonal D) ≠ 0) :
    ENNReal.ofReal ‖det (diagonal D)‖ • (Measure.pi fun _ : ι => μ).map (diagonal D *ᵥ ·) = Measure.pi fun _ => μ := by
  have hD : ∀ i, D i ≠ 0 := by
    intro i
    simp only [det_diagonal, Ne] at h
    exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
  refine (Measure.pi_eq fun s hs' => ?_).symm
  rw [Measure.smul_apply, Measure.map_apply (cont_mulVec _).measurable (MeasurableSet.univ_pi hs')]
  have e1 : ((diagonal D *ᵥ ·) ⁻¹' Set.pi univ s) = Set.pi univ fun i => (D i * ·) ⁻¹' s i := by
    ext f
    simp [mulVec_diagonal]
  have B : ∀ i, ENNReal.ofReal ‖D i‖ * μ ((D i * ·) ⁻¹' s i) = μ (s i) := by
    intro i
    rw [← Measure.map_apply (measurable_const_mul _) (hs' i), hs _ (hD i), Measure.smul_apply, smul_eq_mul,
      ← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), mul_inv_cancel₀ (norm_ne_zero_iff.2 (hD i)),
      ENNReal.ofReal_one, one_mul]
  rw [e1, Measure.pi_pi, smul_eq_mul, det_diagonal, norm_prod,
    ENNReal.ofReal_prod_of_nonneg fun i _ => norm_nonneg (D i), ← Finset.prod_mul_distrib]
  simp only [B]

theorem diag_map' {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure K) [SigmaFinite μ]
    (hs : ∀ a : K, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ) {D : ι → K} (h : det (diagonal D) ≠ 0) :
    (Measure.pi fun _ : ι => μ).map (diagonal D *ᵥ ·) = ENNReal.ofReal ‖det (diagonal D)‖⁻¹ • Measure.pi fun _ => μ := by
  conv_rhs => rw [← diag_map μ hs h]
  have hp : 0 < ‖det (diagonal D)‖ := norm_pos_iff.2 h
  rw [smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_smul]

theorem measurePreserving_transvection_mulVec₂ {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure K) [SigmaFinite μ] [μ.IsAddRightInvariant]
    (t : TransvectionStruct ι K) :
    MeasurePreserving (t.toMatrix *ᵥ ·) (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι => μ) := by
  have ht : Measurable (t.toMatrix *ᵥ ·) := (cont_mulVec _).measurable
  refine ⟨ht, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have h2s : MeasurableSet (univ.pi s) := .pi countable_univ fun i _ ↦ hs i
  simp_rw [← Measure.pi_pi, ← lintegral_indicator_one h2s]
  rw [lintegral_map (measurable_one.indicator h2s) ht]
  refine lintegral_eq_of_lmarginal_eq {t.i} ((measurable_one.indicator h2s).comp ht)
    (measurable_one.indicator h2s) ?_
  simp_rw [lmarginal_singleton]
  ext x
  cases t with | mk t_i t_j t_hij t_c =>
  simp [transvection, add_mulVec, single_mulVec, t_hij.symm, ← Function.update_add,
    lintegral_add_right_eq_self (μ := μ) fun xᵢ ↦ indicator (univ.pi s) 1 (Function.update x t_i xᵢ)]

end GeneralLinearForms.GodementJacquet.LocalFieldLinearChange
