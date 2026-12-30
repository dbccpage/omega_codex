import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.GeneralLinearDensity

open MeasureTheory Set Matrix GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.GodementJacquet GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration
open scoped ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.GeneralLinearHaarMeasure₂

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

theorem left (μ : Measure 𝕜) (hU : ∀ᵐ x ∂muM μ n n, IsUnit (of x)) (g : GL (Fin n) 𝕜)
    (h : (muM μ n n).map (fun x => of.symm (g.val * of x)) = ENNReal.ofReal ((md g.val.det)⁻¹ ^ n) • muM μ n n) :
    (nu μ).map (g * ·) = nu μ :=
  nu_map μ hU _ (measurable_const_mul g) (fun x => of.symm (g.val * of x)) (measurable_matrix_mul_left _) (fun _ => rfl)
    (rho_map μ _ (measurable_matrix_mul_left _) _ (w_pos g) (fun x => w_mul (e g) x) h)

theorem right (μ : Measure 𝕜) (hU : ∀ᵐ x ∂muM μ n n, IsUnit (of x)) (g : GL (Fin n) 𝕜)
    (h : (muM μ n n).map (fun x => of.symm (of x * g.val)) = ENNReal.ofReal ((md g.val.det)⁻¹ ^ n) • muM μ n n) :
    (nu μ).map (· * g) = nu μ :=
  nu_map μ hU _ (measurable_mul_const g) (fun x => of.symm (of x * g.val)) (measurable_matrix_mul_right _) (fun _ => rfl)
    (rho_map μ _ (measurable_matrix_mul_right _) _ (w_pos g) (fun x => (w_mul x (e g)).trans (mul_comm _ _)) h)

theorem haar (μ : Measure 𝕜) [(muM μ n n).IsAddHaarMeasure] (hU : ∀ᵐ x ∂muM μ n n, IsUnit (of x))
    (hl : ∀ g : GL (Fin n) 𝕜, (nu μ).map (g * ·) = nu μ) : (nu (n := n) μ).IsHaarMeasure := by
  have hf : Measurable fun x : Mx n 𝕜 => (f x : ℝ≥0∞) := fm.coe_nnreal_ennreal
  exact
  { lt_top_of_isCompact := by
      intro K hK
      have hK' : IsCompact (e '' K : Set (Mx n 𝕜)) := hK.image emb.continuous
      rw [nu, me.comap_apply, rho, withDensity_apply _ hK'.measurableSet]
      apply setLIntegral_lt_top_of_bddAbove hK'.measure_lt_top.ne
      apply hK'.bddAbove_image
      apply continuous_real_toNNReal.comp_continuousOn
      apply ContinuousOn.pow
      apply (continuous_modulus_field.comp cont_det).continuousOn.inv₀
      rintro _ ⟨u, -, rfl⟩
      exact (md_pos (det_ne u)).ne'
    map_mul_left_eq_self := hl
    open_pos := by
      intro U hU' hne
      have hV : IsOpen (e '' U : Set (Mx n 𝕜)) := emb.isOpenMap _ hU'
      rw [nu, me.comap_apply, rho, withDensity_apply _ hV.measurableSet]
      apply ne_of_gt
      rw [setLIntegral_pos_iff hf]
      refine lt_of_lt_of_le (hV.measure_pos (muM μ n n) (hne.image _)) (measure_mono ?_)
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨?_, u, hu, rfl⟩
      simp only [Function.mem_support, f, ne_eq, ENNReal.coe_eq_zero, Real.toNNReal_eq_zero, not_le]
      exact w_pos u }

theorem main : ModulusCharacterKernelRules → GeneralLinearForms.ArchimedeanRankinSelberg.St_lin → St_hg := by
  intro _ h2 𝕜 _ _ _ μ hμ n
  obtain ⟨hU, -, hL, hR⟩ := h2 𝕜 μ hμ n n
  have s1 : SigmaFinite μ := inferInstance
  have j1 : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
  have j2 : (muM μ n n).IsAddHaarMeasure := by unfold muM; infer_instance
  have k1 : (nu (n := n) μ).IsHaarMeasure := haar μ hU fun g => left μ hU g (hL g)
  have k2 : (nu (n := n) μ).IsMulRightInvariant := ⟨fun g => right μ hU g (hR g)⟩
  have k3 : (nu (n := n) μ).Regular := inferInstance
  exact ⟨nu μ, k1, k2, GeneralLinearForms.Proofs₂.ConvolutionSelfAdjoint.inv_of_right _, fun F => ⟨int_iff μ hU F, int_eq μ hU F⟩⟩

end GeneralLinearForms.Proofs₂.GeneralLinearHaarMeasure₂
