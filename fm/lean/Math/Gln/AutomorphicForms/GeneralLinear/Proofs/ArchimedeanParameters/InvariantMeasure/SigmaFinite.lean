import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.AdmissibleFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.MeasureExtensionality
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentCoordinates

open Matrix MeasureTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaIntegral₃
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

theorem core {X P U ι : Type} [Fintype ι] [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace U]
    (a : Measure X) [SigmaFinite a] (ρ : Measure P) [SigmaFinite ρ] (du : Measure U) [SigmaFinite du]
    (f : P × U → X) (hf : Measurable f) (e : P → ℝ≥0) (he : Measurable e)
    (hm : a = ((ρ.withDensity fun p => (e p : ℝ≥0∞)).prod du).map f) (Ψ : (ι → X) → ℝ≥0∞) (hΨ : Measurable Ψ) :
    ∫⁻ v, Ψ v ∂(Measure.pi fun _ : ι => a) =
      ∫⁻ p, (∫⁻ u, Ψ (fun i => f (p i, u i)) ∂(Measure.pi fun _ : ι => du)) * ((∏ i, e (p i) : ℝ≥0) : ℝ≥0∞) ∂(Measure.pi fun _ : ι => ρ) := by
  have i1 : SigmaFinite (ρ.withDensity fun p => (e p : ℝ≥0∞)) := SigmaFinite.withDensity e
  set b := ρ.withDensity fun p => (e p : ℝ≥0∞) with hb
  have i2 : SigmaFinite ((b.prod du).map f) := hm ▸ inferInstance
  have h1 : (Measure.pi fun _ : ι => a) = (Measure.pi fun _ : ι => b.prod du).map (fun w i => f (w i)) := by
    rw [Measure.pi_map_pi (fun _ => hf.aemeasurable), ← hm]
  have hfm : Measurable fun (w : ι → P × U) i => f (w i) := measurable_pi_lambda fun i => hf.comp (measurable_pi_apply i)
  have hG : Measurable fun z : (ι → P) × (ι → U) => Ψ (fun i => f (z.1 i, z.2 i)) :=
    hΨ.comp (measurable_pi_lambda fun i => hf.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hE : Measurable fun x : ι → P => ((∏ i, e (x i) : ℝ≥0) : ℝ≥0∞) :=
    (Finset.measurable_prod _ fun i _ => he.comp (measurable_pi_apply i)).coe_nnreal_ennreal
  have mp := measurePreserving_arrowProdEquivProdArrow P U ι (fun _ => b) (fun _ => du)
  have h2 := mp.lintegral_comp hG
  rw [h1, lintegral_map hΨ hfm]
  refine Eq.trans h2 ?_
  rw [lintegral_prod _ hG.aemeasurable, hb, GeneralLinearForms.Proofs₂.AdelicComparisonZetaIntegral.pi_wd ρ e he,
    lintegral_withDensity_eq_lintegral_mul _ hE hG.lintegral_prod_right']
  exact lintegral_congr fun p => mul_comm _ _

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

theorem modulus_zero₂ : md (0 : 𝕜) = 0 := by
  have : dd 𝕜 ≠ 0 := by
    have : FiniteDimensional ℝ 𝕜 := FiniteDimensional.rclike_to_real
    exact (Module.finrank_pos (R := ℝ) (M := 𝕜)).ne'
  unfold md; rw [norm_zero, zero_pow this]

theorem sigmaFinite_mG (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (n : ℕ) : SigmaFinite (ArchimedeanRankinSelberg.mG μ n) := by
  have i0 : SigmaFinite (muM μ n n) := by
    have : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
    unfold muM; infer_instance
  have i1 : SigmaFinite ((muM μ n n).withDensity fun x => ENNReal.ofReal ((md (of x).det)⁻¹ ^ n)) :=
    SigmaFinite.withDensity_ofReal _
  unfold ArchimedeanRankinSelberg.mG
  set w := (muM μ n n).withDensity fun x => ENNReal.ofReal ((md (of x).det)⁻¹ ^ n) with hw
  let τ : GL (Fin n) 𝕜 → Mx n 𝕜 := fun g => of.symm g.val
  have hτ : Measurable τ := by
    have h : Continuous fun g : GL (Fin n) 𝕜 => g.val := Units.continuous_val
    have : Continuous τ := h
    exact this.measurable
  have hd : Continuous fun M : Mx n 𝕜 => (of M).det := Continuous.matrix_det continuous_id
  have hs : MeasurableSet {M : Mx n 𝕜 | ¬ IsUnit (of M)} := by
    have : {M : Mx n 𝕜 | ¬ IsUnit (of M)} = {M | (of M).det = 0} := by
      ext M; simp [Matrix.isUnit_iff_isUnit_det]
    rw [this]; exact (isClosed_eq hd continuous_const).measurableSet
  have hN : w {M : Mx n 𝕜 | ¬ IsUnit (of M)} = 0 := by
    rw [hw, withDensity_apply _ hs, setLIntegral_congr_fun (g := fun _ => 0) hs, lintegral_zero]
    intro x hx
    have h0 : (of x).det = 0 := by
      by_contra h; exact hx ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
    have hn : n ≠ 0 := by
      rintro rfl; rw [Matrix.det_isEmpty] at h0; exact one_ne_zero h0
    simp only [h0, modulus_zero₂, _root_.inv_zero, zero_pow hn, ENNReal.ofReal_zero]
  refine ⟨⟨⟨fun k => τ ⁻¹' spanningSets w k, fun _ => trivial, fun k => ?_, ?_⟩⟩⟩
  · rw [Measure.map_apply GeneralLinearForms.Proofs₂.InvariantArchimedeanIntegral.gm_meas (hτ (measurableSet_spanningSets w k))]
    calc w (gm ⁻¹' (τ ⁻¹' spanningSets w k)) ≤ w (spanningSets w k ∪ {M : Mx n 𝕜 | ¬ IsUnit (of M)}) := by
          refine measure_mono fun x hx => ?_
          by_cases h : IsUnit (of x)
          · left
            have : τ (gm x) = x := by show of.symm (gm x).val = x; rw [GeneralLinearForms.Proofs₂.InvariantArchimedeanIntegral.gm_val h]; rfl
            rw [← this]; exact hx
          · right; exact h
      _ ≤ w (spanningSets w k) + w {M : Mx n 𝕜 | ¬ IsUnit (of M)} := measure_union_le _ _
      _ < ⊤ := by rw [hN, add_zero]; exact measure_spanningSets_lt_top w k
  · rw [← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ]

end GeneralLinearForms.Proofs₂.IwasawaIntegral₃
