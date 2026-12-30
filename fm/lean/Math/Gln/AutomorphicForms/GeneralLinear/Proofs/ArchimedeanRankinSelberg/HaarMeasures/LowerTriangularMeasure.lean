import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.LongElementConjugation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LowerTriangularIntegration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.St_sc → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → ArchimedeanRankinSelberg.St_hg → IwasawaProductMeasureFormula → LowerIwasawaMeasureFormula := by
  intro hsc _ _ hhg hink 𝕜 _ _ _ μ hμ r ν hν
  have := hμ
  have := hν.1
  have a1 : SigmaFinite μ := inferInstance
  have a2 : SFinite ((Measure.pi fun _ : Fin r => μ).withDensity BorelSubgroupHaarMeasure.W) := inferInstance
  have a3 : SFinite ((Measure.pi fun _ : BorelSubgroupHaarMeasure.UpperEntryIndex r => μ).prod ((Measure.pi fun _ : Fin r => μ).withDensity BorelSubgroupHaarMeasure.W)) := inferInstance
  have hsB : SFinite (mB μ r) := by rw [BorelSubgroupHaarMeasure.borelMeasure_eq_map_prod]; infer_instance
  obtain ⟨c, hc, H⟩ := hink 𝕜 μ hμ r ν hν
  refine ⟨c, hc, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  have hm : Measurable fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => ArchimedeanWhittakerIntegrals.lw p.2 * p.1 := (measurable_lw.comp measurable_snd).mul measurable_fst
  have hR : ∫⁻ g, F g ∂(ENNReal.ofReal c • mG μ r) = ∫⁻ g, F (wl r * g) ∂(ENNReal.ofReal c • mG μ r) := by
    rw [lintegral_smul_measure, lintegral_smul_measure]
    congr 1
    conv_lhs => rw [← ((hhg 𝕜 μ hμ r).2.2.1 (wl r)).1]
    rw [lintegral_map hF (measurable_const_mul _)]
  have hF2 : Measurable fun x : GL (Fin r) 𝕜 × GL (Fin r) 𝕜 => F (wl r * (x.1 * x.2)) := hF.comp ((measurable_fst.mul measurable_snd).const_mul _)
  rw [hR, ← H, lintegral_map (f := fun g => F (wl r * g)) (hF.comp (measurable_const_mul _)) (g := fun x : GL (Fin r) 𝕜 × GL (Fin r) 𝕜 => x.1 * x.2) (measurable_fst.mul measurable_snd),
    lintegral_prod_symm (fun x : GL (Fin r) 𝕜 × GL (Fin r) 𝕜 => F (wl r * (x.1 * x.2))) hF2.aemeasurable,
    lintegral_map hF hm, lintegral_prod (fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => F (ArchimedeanWhittakerIntegrals.lw p.2 * p.1)) (hF.comp hm).aemeasurable]
  have h1 : ∀ o, ∫⁻ b, F (ArchimedeanWhittakerIntegrals.lw b * o) ∂((Measure.pi fun _ : Tri r => μ).withDensity fun b => ENNReal.ofReal (∏ a : Fin r, md (b (dgT a)) ^ (-(a.val : ℝ) - 1))) =
      ∫⁻ x, F (wl r * x * (wl r)⁻¹ * o) ∂mB μ r := fun o => by
    have hFo : Measurable fun g => F (g * o) := hF.comp (measurable_mul_const o)
    rw [← core μ (hsc 𝕜 μ hμ) hFo]
    show ∫⁻ b, (fun b => F (ArchimedeanWhittakerIntegrals.lw b * o)) b ∂((Measure.pi fun _ : Tri r => μ).withDensity rho) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ rho_meas (show Measurable fun b : Tri r → 𝕜 => F (ArchimedeanWhittakerIntegrals.lw b * o) from hFo.comp measurable_lw)]
    simp only [Pi.mul_apply, mul_comm]
  simp only [h1]
  have hK : Measurable fun o => ∫⁻ x, F (wl r * x * (wl r)⁻¹ * o) ∂mB μ r :=
    Measurable.lintegral_prod_left' (f := fun x : GL (Fin r) 𝕜 × GL (Fin r) 𝕜 => F (wl r * x.1 * (wl r)⁻¹ * x.2))
      (hF.comp (((measurable_fst.const_mul _).mul_const _).mul measurable_snd))
  conv_lhs => rw [← (hν.2.2 (wl r) TelescopingExponentProduct₂.unitary_longElement).1]
  rw [lintegral_map hK (measurable_const_mul _)]
  refine lintegral_congr fun o => lintegral_congr fun x => ?_
  congr 1; group

end GeneralLinearForms.Proofs₂.LowerTriangularIntegration
