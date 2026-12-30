import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Cutoff.IwasawaIntegral

open Matrix MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffRealPlace
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.Proofs₂.ParameterTestIntegral

theorem main : CutoffWhittakerIntegral := by
  intro r ν hν W' s₁ hW _ hW1
  obtain ⟨hK, hUK, _⟩ := GeneralLinearForms.Proofs₂.SmoothIwasawaBounds.main GeneralLinearForms.Proofs₂.ArchimedeanIwasawaDecomposition₂.main ℝ r
  have : IsProbabilityMeasure ν := hν.1
  have i1 : (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)).IsAddHaarMeasure := inferInstance
  have i2 : SigmaFinite (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) := inferInstance
  have i3 : (muM (volume : Measure ℝ) r 0).IsAddHaarMeasure := by unfold muM; infer_instance
  have hf : Continuous fun x : GL (Fin r) ℝ => W' x * mp x.val.det s₁ / W' 1 := by
    refine (hW.mul ?_).div_const _
    unfold mp
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp L_cont))
  have hV : (fun x : GL (Fin r) ℝ => W' x * mp x.val.det s₁ / W' 1) ⁻¹' Metric.ball 1 (1 / 4) ∈ 𝓝 1 := by
    refine hf.continuousAt.preimage_mem_nhds ?_
    have : W' 1 * mp (1 : GL (Fin r) ℝ).val.det s₁ / W' 1 = 1 := by
      rw [Units.val_one, det_one, mp_one, mul_one, div_self hW1]
    rw [this]; exact Metric.ball_mem_nhds _ (by norm_num)
  have hV2 : (fun x : GL (Fin r) ℝ => Real.log (md x.val.det)) ⁻¹' Metric.ball 0 1 ∈ 𝓝 1 := by
    refine (L_cont (𝕜 := ℝ) (r := r)).continuousAt.preimage_mem_nhds ?_
    have : Real.log (md (1 : GL (Fin r) ℝ).val.det) = 0 := by
      rw [Units.val_one, det_one]; simp [md]
    rw [this]; exact Metric.ball_mem_nhds _ one_pos
  obtain ⟨δ, hδ, hδV⟩ := nhds_one (Filter.inter_mem hV hV2)
  obtain ⟨δ', hδ', hek⟩ := exists_norm_ek_sub_one_lt (𝕜 := ℝ)
  have hD : (0 : ℝ) < r * r + 1 := by positivity
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ η ≤ δ' / (r * r + 1) :=
    ⟨min δ (δ' / (r * r + 1)), lt_min hδ (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ε, hε, Hs⟩ := support_near_identity_bounds (𝕜 := ℝ) r η hη
  refine ⟨ε, hε, fun a ⟨ha, ha1, hau, hasup⟩ => ?_⟩
  obtain ⟨c1, c2⟩ := Qh_cont ha hW
  have hbox : ∀ (t : Fin r → ℝˣ) o (Y : Fin r → Fin 0 → ℝ), IsUnitaryGL o → a (dg t * o) ≠ 0 →
      (∀ i, 1 / 2 ≤ ‖(t i).val‖ ∧ ‖(t i).val‖ ≤ 2) ∧ ∀ c d, ‖Y c d‖ ≤ 1 := by
    intro t o Y ho h0
    obtain ⟨u, σ, τ, hu, hσ, hl, _, _⟩ := hasup _ h0
    exact ⟨(Hs t o u σ ho hu hσ hl).2.2.2, fun c d => d.elim0⟩
  have hL : ∀ (t : Fin r → ℝˣ) o, IsUnitaryGL o → a (dg t * o) ≠ 0 → |Real.log (md (dg t * o).val.det)| ≤ 1 := by
    intro t o ho h0
    obtain ⟨u, σ, τ, hu, hσ, hl, _, _⟩ := hasup _ h0
    obtain ⟨_, k2, k3, _⟩ := Hs t o u σ ho hu hσ hl
    have := (hδV (dg t * o) (fun a b => (k3 a b).trans hη1) (fun a b => (k2 a b).trans hη1)).2
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
    exact this.le
  have s1 : Sp (IwasawaIntegrand a W') := fun s t o Y ho h0 =>
    hbox t o Y ho (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
  have s2 : Sp (Qh' a W') := fun s t o Y ho h0 =>
    hbox t o Y ho (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
  have hint := fun s => integrable_parametrisedIntegrand ν (Measure.pi fun _ : Fin r => (volume : Measure ℝ)) (muM volume r 0) hK hν.2.1 _ c1 s1 s
  have hIN := fun s => (integral_eq_iwasawa_product_integral ν a W' s (hint s)).2
  simp only [hIN]
  refine ⟨fun s => (integral_eq_iwasawa_product_integral ν a W' s (hint s)).1, differentiable_integral_parametrisedIntegrand ν _ _ hK hν.2.1 _ _ c1 c2 s1 s2 (Qh_der a W'), ?_,
    posJ ν _ _ hK hν.2.1 (fun V hV => nu_pos hν hK (fun o ho => (hUK o o ho ho).2.1) hV) _ c1 s1 s₁ (W' 1) hW1 ?_ ?_⟩
  · set I : ℝ := ∫ p, ‖ParametrisedIntegrand (IwasawaIntegrand a W') 0 p‖ ∂((ν.prod (Measure.pi fun _ : Fin r => (volume : Measure ℝ))).prod (muM volume r 0))
      with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
    refine ⟨max 1 I, fun s => ?_⟩
    have h1 := norm_integral_le_of_norm_le ((hint 0).norm.const_mul (Real.exp ‖s‖))
      ((ae_unitary_prod_prod ν _ _ hν.2.1).mono fun p hp => norm_iwasawaIntegrand_le_exp_mul a W' hL s p hp)
    rw [integral_const_mul, ← hI] at h1
    refine h1.trans ?_
    rw [mul_comm]
    refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _))
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  · intro t o Y ho
    by_cases h0 : a (dg t * o) = 0
    · simp [IwasawaIntegrand, h0]
    · obtain ⟨u, σ, τ, hu, hσ, hl, hτ, haσ⟩ := hasup _ h0
      obtain ⟨k1, k2, k3, _⟩ := Hs t o u σ ho hu hσ hl
      have e1 : IwasawaIntegrand a W' (s₁, dg t * o, Y) / W' 1 = ek ((1 : ℝ) * GeneralLinearForms.SymmetricFunctions.sup 0 u) *
          (W' (dg t * o) * mp (dg t * o).val.det s₁ / W' 1) * (τ : ℂ) := by
        simp only [IwasawaIntegrand]
        have : a (dg t * o) = ek ((1 : ℝ) * GeneralLinearForms.SymmetricFunctions.sup 0 u) * τ := by rw [hl, hau u σ hu, haσ]
        rw [this]; ring
      rw [e1, Complex.re_mul_ofReal]
      refine mul_nonneg (re_pos (hek _ ?_) ?_) hτ
      · rw [one_mul]
        have h3 := sup_small k1 hη.le
        have h4 := (le_div_iff₀ hD).1 hη2
        nlinarith
      · have := (hδV (dg t * o) (fun a b => (k3 a b).trans hη1) (fun a b => (k2 a b).trans hη1)).1
        rwa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this
  · simp only [IwasawaIntegrand]
    rw [ha1, Units.val_one, det_one, mp_one]; ring

end GeneralLinearForms.Proofs₂.CutoffRealPlace
