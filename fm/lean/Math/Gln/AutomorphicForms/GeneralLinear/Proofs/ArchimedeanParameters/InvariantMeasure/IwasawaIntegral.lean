import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.SigmaFinite

open Matrix MeasureTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaIntegral₃
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.InvariantArchimedeanIntegral

theorem main : ArchimedeanRankinSelberg.St_inf → ProductIwasawaIntegration := by
  intro hinf 𝕜 _ _ _ ι _ μ hμ m ν hν
  obtain ⟨c, hc, H, -⟩ := hinf 𝕜 μ hμ m ν hν
  have i1 : IsProbabilityMeasure ν := hν.1
  have i2 := sigmaFinite_mG μ m
  refine ⟨(c⁻¹) ^ (Fintype.card ι), by positivity, fun θ Φ hθ h1 hΦ hinv => ?_⟩
  have i3 : SigmaFinite (Measure.pi fun _ : Fin m => μ) := inferInstance
  set du := Measure.pi fun _ : {p : Fin m × Fin m // p.1 < p.2} => μ with hdu
  have i4 : SigmaFinite du := by rw [hdu]; infer_instance
  set ρ := ν.prod (Measure.pi fun _ : Fin m => μ) with hρ
  have i5 : SigmaFinite ρ := by rw [hρ]; infer_instance
  let e : GL (Fin m) 𝕜 × (Fin m → 𝕜) → ℝ≥0 := fun p => (c⁻¹).toNNReal * (dl p).toNNReal
  let f : (GL (Fin m) 𝕜 × (Fin m → 𝕜)) × ({p : Fin m × Fin m // p.1 < p.2} → 𝕜) → GL (Fin m) 𝕜 := fun z => nN z.2 * tk z.1
  have hf : Measurable f := (nN_meas.comp measurable_snd).mul (measurable_tk.comp measurable_fst)
  have he : Measurable e := (measurable_dl.ennreal_toNNReal).const_mul _
  have he' : ∀ q, (e q : ℝ≥0∞) = ENNReal.ofReal c⁻¹ * dl q := by
    intro q
    have : dl q ≠ ⊤ := by unfold dl; exact ENNReal.ofReal_ne_top
    simp only [e, ENNReal.coe_mul, ENNReal.coe_toNNReal this]; rfl
  have hm : ArchimedeanRankinSelberg.mG μ m = ((ρ.withDensity fun p => (e p : ℝ≥0∞)).prod du).map f := by
    have j1 : SigmaFinite (ρ.withDensity fun p => (e p : ℝ≥0∞)) := SigmaFinite.withDensity e
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have hK : Measurable fun p => ∫⁻ u, F (f (p, u)) ∂du := (hF.comp hf).lintegral_prod_right'
    have hKd : Measurable fun p => (∫⁻ u, F (f (p, u)) ∂du) * dl p := hK.mul measurable_dl
    have hFf : Measurable fun z => F (f z) := hF.comp hf
    have H' : ENNReal.ofReal c * ∫⁻ x, F x ∂ArchimedeanRankinSelberg.mG μ m = ∫⁻ p, (∫⁻ u, F (f (p, u)) ∂du) * dl p ∂ρ := by
      rw [H F hF, hρ, lintegral_prod _ hKd.aemeasurable]
      refine lintegral_congr fun o => lintegral_congr fun t => ?_
      have hq : Measurable fun u => F (f ((o, t), u)) := hF.comp (hf.comp measurable_prodMk_left)
      rw [← lintegral_mul_const _ hq]
      simp only [f, tk, dl, mul_assoc]
    rw [lintegral_map hF hf, lintegral_prod _ hFf.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ he.coe_nnreal_ennreal hK]
    have h3 : ∀ p, ((fun p => (e p : ℝ≥0∞)) * fun p => ∫⁻ u, F (f (p, u)) ∂du) p
        = ENNReal.ofReal c⁻¹ * ((∫⁻ u, F (f (p, u)) ∂du) * dl p) := by
      intro p; rw [Pi.mul_apply, he']; ring
    simp only [h3]
    rw [lintegral_const_mul _ hKd, ← H', ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le),
      inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
  have hΨ : Measurable fun v : ι → GL (Fin m) 𝕜 => Φ v * ∏ i, θ (v i) :=
    hΦ.mul (Finset.measurable_prod _ fun i _ => hθ.comp (measurable_pi_apply i))
  have hT : Measurable fun p : ι → GL (Fin m) 𝕜 × (Fin m → 𝕜) => Φ (fun i => tk (p i)) * ∏ i, dl (p i) :=
    (hΦ.comp (measurable_pi_lambda fun i => measurable_tk.comp (measurable_pi_apply i))).mul
      (Finset.measurable_prod _ fun i _ => measurable_dl.comp (measurable_pi_apply i))
  rw [core (ι := ι) (ArchimedeanRankinSelberg.mG μ m) ρ du f hf e he hm _ hΨ, ← lintegral_const_mul _ hT]
  refine lintegral_congr fun p => ?_
  have h4 : ∀ u : ι → {p : Fin m × Fin m // p.1 < p.2} → 𝕜, Φ (fun i => f (p i, u i)) = Φ (fun i => tk (p i)) :=
    fun u => hinv (fun i => nN (u i)) _ fun i => GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_uni _
  simp only [h4]
  have hq : Measurable fun u : ι → {p : Fin m × Fin m // p.1 < p.2} → 𝕜 => ∏ x, θ (f (p x, u x)) :=
    Finset.measurable_prod _ fun i _ => hθ.comp (hf.comp (measurable_prodMk_left.comp (measurable_pi_apply i)))
  rw [lintegral_const_mul _ hq,
    GeneralLinearForms.Proofs₂.AdelicComparisonZetaIntegral.lint_pi (fun _ => du) (fun i x => θ (f (p i, x))) fun i => hθ.comp (hf.comp measurable_prodMk_left)]
  have h5 : ∀ i, ∫⁻ x, θ (f (p i, x)) ∂du = 1 := fun i => h1 (tk (p i))
  simp only [h5, Finset.prod_const_one, mul_one, ENNReal.ofNNReal_finsetProd, he']
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← ENNReal.ofReal_pow (inv_nonneg.2 hc.le)]
  ring

end GeneralLinearForms.Proofs₂.IwasawaIntegral₃
