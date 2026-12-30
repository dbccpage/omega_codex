import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.InductiveIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.Properties

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem mp_int {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {a : Measure α} {b : Measure β} {T : α → β}
    (h : MeasurePreserving T a b) (F : β → ℂ) (hF : Integrable F b) :
    Integrable (fun x => F (T x)) a ∧ ∫ x, F (T x) ∂a = ∫ y, F y ∂b :=
  ⟨h.integrable_comp_of_integrable hF, by
    have := integral_map h.aemeasurable (f := F) (by rw [h.map_eq]; exact hF.1)
    rw [h.map_eq] at this; exact this.symm⟩

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem reord (μ : Measure 𝕜) [SigmaFinite μ] (q : ℕ) (i : Fin (q + 1)) :
    MeasurePreserving (fun p : 𝕜 × (𝕜 × (Fin q → 𝕜)) => ((p.2.1, i.insertNth p.1 p.2.2) : 𝕜 × (Fin (q + 1) → 𝕜)))
      (μ.prod (μ.prod (Measure.pi fun _ => μ))) (μ.prod (Measure.pi fun _ => μ)) := by
  have f1 := (measurePreserving_prodAssoc μ μ (Measure.pi fun _ : Fin q => μ)).symm
  have f2 := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id (Measure.pi fun _ : Fin q => μ))
  have f3 := measurePreserving_prodAssoc μ μ (Measure.pi fun _ : Fin q => μ)
  have f4 := (MeasurePreserving.id μ).prod (measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) => μ) i).symm
  exact f4.comp (f3.comp (f2.comp f1))

theorem shear (μ : Measure 𝕜) [SigmaFinite μ] (hsc : ∀ a : 𝕜, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ)
    {Z : Type} [MeasurableSpace Z] (lam : Measure Z) [SFinite lam] (τ : Z → 𝕜) (hτ : Measurable τ) (h0 : ∀ᵐ z ∂lam, τ z ≠ 0) :
    MeasurePreserving (fun p : 𝕜 × Z => (τ p.2 * p.1, p.2)) ((μ.prod lam).withDensity fun p => ENNReal.ofReal (md (τ p.2)))
      (μ.prod lam) := by
  have hT : Measurable (fun p : 𝕜 × Z => (τ p.2 * p.1, p.2)) :=
    ((hτ.comp measurable_snd).mul measurable_fst).prodMk measurable_snd
  refine ⟨hT, Measure.ext fun A hA => ?_⟩
  have hd : Measurable (fun p : 𝕜 × Z => ENNReal.ofReal (md (τ p.2))) :=
    (GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.continuous_modulus₆.measurable.comp (hτ.comp measurable_snd)).ennreal_ofReal
  rw [Measure.map_apply hT hA, withDensity_apply _ (hT hA), ← lintegral_indicator (hT hA),
    lintegral_prod_symm _ (hd.indicator (hT hA)).aemeasurable, Measure.prod_apply_symm hA]
  refine lintegral_congr_ae (h0.mono fun z hz => ?_)
  have hB : MeasurableSet ((fun x : 𝕜 => (x, z)) ⁻¹' A) := measurable_prodMk_right hA
  have e1 : (fun s : 𝕜 => Set.indicator ((fun p : 𝕜 × Z => (τ p.2 * p.1, p.2)) ⁻¹' A) (fun p => ENNReal.ofReal (md (τ p.2))) (s, z)) =
      Set.indicator ((τ z * ·) ⁻¹' ((fun x : 𝕜 => (x, z)) ⁻¹' A)) (fun _ => ENNReal.ofReal (md (τ z))) := by
    funext s; simp [Set.indicator]
  have hp := GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.md_pos hz
  show ∫⁻ s : 𝕜, Set.indicator ((fun p : 𝕜 × Z => (τ p.2 * p.1, p.2)) ⁻¹' A) (fun p => ENNReal.ofReal (md (τ p.2))) (s, z) ∂μ = _
  rw [e1, lintegral_indicator_const ((measurable_const_mul _) hB), ← Measure.map_apply (measurable_const_mul _) hB, hsc _ hz,
    Measure.smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]

theorem cv (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (hsc : ∀ a : 𝕜, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ)
    (N q : ℕ) (h : N = q + 1) (F : 𝕜 × (Fin N → 𝕜) → ℂ) (hF : Integrable F (μ.prod (Measure.pi fun _ => μ))) :
    Integrable (fun p : 𝕜 × (𝕜 × (Fin q → 𝕜)) => (md p.2.1 : ℂ) *
      F (p.2.1, fun i => (Fin.cons (p.2.1 * p.1) p.2.2 : Fin (q + 1) → 𝕜) (Fin.cast h i))) (μ.prod (μ.prod (Measure.pi fun _ => μ))) ∧
    ∫ p : 𝕜 × (𝕜 × (Fin q → 𝕜)), (md p.2.1 : ℂ) *
      F (p.2.1, fun i => (Fin.cons (p.2.1 * p.1) p.2.2 : Fin (q + 1) → 𝕜) (Fin.cast h i)) ∂(μ.prod (μ.prod (Measure.pi fun _ => μ))) =
      ∫ p, F p ∂(μ.prod (Measure.pi fun _ => μ)) := by
  subst h
  have r := mp_int (reord μ q 0) F hF
  have h0 : ∀ᵐ z ∂(μ.prod (Measure.pi fun _ : Fin q => μ)), z.1 ≠ 0 := by
    refine Measure.quasiMeasurePreserving_fst.ae (p := fun t : 𝕜 => t ≠ 0) ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := μ) (0 : 𝕜))] with t ht
    simpa using ht
  have s := mp_int (shear μ hsc (μ.prod (Measure.pi fun _ : Fin q => μ)) (fun z => z.1) measurable_fst h0) _ r.1
  have hd : Measurable (fun p : 𝕜 × (𝕜 × (Fin q → 𝕜)) => ENNReal.ofReal (md p.2.1)) :=
    (GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.continuous_modulus₆.measurable.comp (measurable_fst.comp measurable_snd)).ennreal_ofReal
  have hl : ∀ᵐ p ∂(μ.prod (μ.prod (Measure.pi fun _ : Fin q => μ))), ENNReal.ofReal (md p.2.1) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have e : ∀ p : 𝕜 × (𝕜 × (Fin q → 𝕜)), (ENNReal.ofReal (md p.2.1)).toReal • F (p.2.1, (0 : Fin (q + 1)).insertNth (p.2.1 * p.1) p.2.2) =
      (md p.2.1 : ℂ) * F (p.2.1, fun i => (Fin.cons (p.2.1 * p.1) p.2.2 : Fin (q + 1) → 𝕜) (Fin.cast rfl i)) := by
    intro p
    rw [ENNReal.toReal_ofReal (by unfold md; positivity), Complex.real_smul, Fin.insertNth_zero']
    rfl
  have s1 := (integrable_withDensity_iff_integrable_smul' hd hl).1 s.1
  have s2 := s.2
  rw [integral_withDensity_eq_integral_toReal_smul hd hl] at s2
  simp only [e] at s1 s2
  exact ⟨s1, s2.trans r.2⟩

end GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep
