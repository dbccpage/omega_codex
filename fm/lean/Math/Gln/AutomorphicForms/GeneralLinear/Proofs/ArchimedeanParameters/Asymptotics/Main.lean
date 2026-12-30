import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Asymptotics.IntegralFormula

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTorusAsymptotics
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.ModulusPowerProductNorm GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma Ph_zero_one_apply (c : 𝕜) (f : GL (Fin n) 𝕜 → ℂ) (v) : ScaledJacquetIntegrand c f (0, 1) v = f (wl n * nN v) * gg c v := by
  unfold ScaledJacquetIntegrand gg; simp only [mul_one]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem I0 (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (c : 𝕜) (f : GL (Fin n) 𝕜 → ℂ) (fc : Continuous f) (δ : ℝ)
    (hg : ∀ v, ‖v‖ < δ → 0 < (gg (n := n) c v).re)
    (hr : ∀ u : ({p : Fin n × Fin n // p.1 < p.2} → 𝕜), ∃ r : ℝ, 0 ≤ r ∧ f (wl n * nN u) = r)
    (hne : f (wl n * nN (0 : ({p : Fin n × Fin n // p.1 < p.2} → 𝕜))) ≠ 0)
    (hs : ∀ u : ({p : Fin n × Fin n // p.1 < p.2} → 𝕜), f (wl n * nN u) ≠ 0 → ‖u‖ < δ)
    (K : Set ({p : Fin n × Fin n // p.1 < p.2} → 𝕜)) (hK : IsCompact K) (h0 : ∀ u ∉ K, f (wl n * nN u) = 0) :
    ∫ v, ScaledJacquetIntegrand c f (0, 1) v ∂(Measure.pi fun _ => μ) ≠ 0 := by
  have := hμ
  have hre : ∀ v, (ScaledJacquetIntegrand c f (0, 1) v).re = (f (wl n * nN v)).re * (gg c v).re := fun v => by
    obtain ⟨r, -, h⟩ := hr v
    rw [Ph_zero_one_apply, h]; simp
  refine int_ne _ _ (continuous_of_continuous_uncurry₂ (ScaledJacquetIntegrand c f) (continuous_uncurry_Ph c f fc) _) (HasCompactSupport.intro hK fun v hv => by rw [Ph_zero_one_apply, h0 v hv, zero_mul]) (fun v => ?_) 0 ?_
  · rw [hre]
    obtain ⟨r, r0, h⟩ := hr v
    by_cases hz : f (wl n * nN v) = 0
    · rw [hz]; simp
    · rw [h]; exact mul_nonneg (by simpa using r0) (hg v (hs v hz)).le
  · rw [hre]
    obtain ⟨r, r0, h⟩ := hr 0
    refine mul_ne_zero ?_ (hg 0 (hs 0 hne)).ne'
    rw [h] at hne ⊢
    simpa using hne

theorem main : ArchimedeanParameters.St_cc → ArchimedeanWhittaker.St_lam → ArchimedeanWhittakerIntegrals.St_sc → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → WhittakerAsymptoticLowerBound := by
  intro hcc hlam hsc hch 𝕜 _ _ _ μ hSD n c L x hc hlen
  have hμ := hSD.1
  obtain ⟨m, rfl, hm⟩ : ∃ m, n = m + 1 ∧ L.length = m := ⟨L.length, by simpa using hlen.symm, rfl⟩
  have hget : (L ++ [x]).getD m 0 = x := by subst hm; simp
  obtain ⟨δ, hδ, hg⟩ := exists_gg_pos_of_norm_lt (n := m + 1) c
  obtain ⟨f, hf, hr, hne, hs, U0, hU0, K, hK, hv⟩ := hcc 𝕜 (m + 1) (L ++ [x]) δ hδ
  have fc := f_cont f hf.1
  have hI := I0 μ hμ c f fc δ hg hr hne hs K hK (fun u hu => by simpa using hv 1 (mem_of_mem_nhds hU0) u hu)
  have : FirstCountableTopology (GL (Fin (m + 1)) 𝕜) := by
    have h1 : FirstCountableTopology (Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) := (inferInstance : FirstCountableTopology (Fin (m + 1) → Fin (m + 1) → 𝕜))
    have h2 : FirstCountableTopology (Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.firstCountableTopology
    exact Units.isEmbedding_embedProduct.isInducing.firstCountableTopology
  have hU1 : ∀ᶠ y : 𝕜 × GL (Fin (m + 1)) 𝕜 in 𝓝 (0, 1), y.2 ∈ U0 := continuous_snd.continuousAt.eventually hU0
  have hca := cont_int (Measure.pi fun _ : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} => μ) (ScaledJacquetIntegrand c f) (continuous_uncurry_Ph c f fc) (0, 1) K hK hK.measurableSet
    (hU1.mono fun y hy v hvK => by unfold ScaledJacquetIntegrand; rw [hv y.2 hy v hvK, zero_mul])
  set I := ∫ v, ScaledJacquetIntegrand c f (0, 1) v ∂(Measure.pi fun _ => μ) with hIdef
  have hpos : 0 < ‖I‖ := norm_pos_iff.2 hI
  have hev : ∀ᶠ y : 𝕜 × GL (Fin (m + 1)) 𝕜 in 𝓝 (0, 1), ‖I‖ / 2 < ‖∫ v, ScaledJacquetIntegrand c f y v ∂(Measure.pi fun _ => μ)‖ :=
    ContinuousAt.eventually_lt continuousAt_const hca.norm (by simp only [← hIdef]; linarith)
  obtain ⟨u, w, hu, h0u, hw, h1w, huw⟩ := mem_nhds_prod_iff'.1 (hev.and hU1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu 0 h0u
  refine ⟨f, hf, w, ‖I‖ / 2, ε ^ dd 𝕜, hw, h1w, by positivity, by positivity, fun t η hη ht => ?_⟩
  have ht' : ‖t.val‖ < ε := lt_of_pow_lt_pow_left₀ (dd 𝕜) hε.le ht
  obtain ⟨a1, a2⟩ := huw (Set.mk_mem_prod (hball (by simpa using ht')) hη)
  rw [form hsc hch μ hμ m c (L ++ [x]) (hlam 𝕜 μ (m + 1) c hSD hc) f hf t η K hK (hv η a2), hget, mul_comm]
  exact mul_le_mul_of_nonneg_left a1.le (Real.rpow_nonneg (by unfold md; positivity) _)

end GeneralLinearForms.Proofs₂.WhittakerTorusAsymptotics
