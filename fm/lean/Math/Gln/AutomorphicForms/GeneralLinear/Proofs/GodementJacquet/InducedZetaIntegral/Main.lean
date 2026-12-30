import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.InducedZetaIntegral.CutoffLimit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaCutoffLimit
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem main : St_fin1 → St_lin → ZetaIntegrandIntegrable → PrincipalSeriesModerateGrowth₂ → St_cut → ZetaIntegralsFiniteDimensional := by
  intro h1 hlin hzi hzb hcut K _ _ _ _ μ Kp Ts hL n χ 𝒬 H _ j θ hS hθ f hf Ψ hΨ
  obtain ⟨hfI, hfc, -, -⟩ := hS.ind f hf
  have hLGf := (hzb K μ Kp Ts hL n χ hS.isModerateCharacterFamily₂ f hfI hfc).1
  obtain ⟨r1, hr1⟩ := exists_continuous_and_norm_le_sz_pow_of_lg _ f hLGf
  obtain ⟨r2, hr2⟩ := exists_continuous_and_norm_le_sz_pow_of_lg j (θ f) (hθ f hf).1
  obtain ⟨σ1, hσ1⟩ := int_main (n := n) hzi hL r1
  obtain ⟨σ2, hσ2⟩ := int_main (n := n) hzi hL r2
  obtain ⟨N, κr, c, hc, hdec⟩ := dec_W hL h1 Ψ hΨ
  obtain ⟨ρ, hρ, hρlim⟩ := hcut K μ Kp Ts hL n
  haveI := finiteDimensional_inducedTranslateSubspace hL h1 χ Ψ hΨ
  have hΨc : Continuous Ψ := (hL.dec n Ψ hΨ).1
  have hTr : ∀ r, lt (κr r).1⁻¹ Ψ ∈ Ts n := fun r => (hL.dec n Ψ hΨ).2.2.2.1 _ ((Kp n).inv_mem (κr r).2)
  have hρm : ∀ R, Measurable (ρ R) := fun R => (hρ R).1.1.measurable
  have hdetinv : ∀ κ : Kp n, ‖(κ.1⁻¹ : GL (Fin n) K).val.det‖ = 1 := fun κ =>
    ((hL.cpt n).2 _ ((Kp n).inv_mem κ.2)).2.1
  refine ⟨InducedTranslateSubspace Kp χ Ψ, inducedTranslateSubspace_le χ 𝒬 hS Ψ hΨ, inferInstance, max σ1 σ2 + (n + 1) / 2, fun s hs => ?_⟩
  have hs1 : σ1 ≤ s.re - (n + 1) / 2 := by have := le_max_left σ1 σ2; linarith
  have hs2 : σ2 ≤ s.re - (n + 1) / 2 := by have := le_max_right σ1 σ2; linarith
  have hbf : ∀ g, Continuous (fun y => f (g * y)) ∧ ∃ B, ∀ x, ‖f (g * x)‖ ≤ B * sz x ^ r1 := fun g => hr1 g
  have hintf : ∀ g, ∀ Ψ' ∈ Ts n, ∀ b : Mx n K → ℂ, Measurable b → (∀ x, ‖b x‖ ≤ 1) →
      Integrable (fun x => ex0 (fun y => f (g * y)) x * (b x * Ψ' x * ew n s x)) (muM μ n n) := by
    intro g Ψ' hΨ' b hb hb1
    obtain ⟨B, hB⟩ := (hbf g).2
    exact hσ1 _ B (hbf g).1 hB Ψ' hΨ' b hb hb1 s hs1
  have hintθ : ∀ g, ∀ b : Mx n K → ℂ, Measurable b → (∀ x, ‖b x‖ ≤ 1) →
      Integrable (fun x => ex0 (fun y => θ f (g * j y)) x * (b x * Ψ x * ew n s x)) (muM μ n n) := by
    intro g b hb hb1
    obtain ⟨B, hB⟩ := (hr2 g).2
    exact hσ2 _ B (hr2 g).1 hB Ψ hΨ b hb hb1 s hs2
  have hone : ∀ (G : Mx n K → ℂ) (φ : Mx n K → ℂ),
      (fun x => G x * ((fun _ => (1 : ℂ)) x * φ x)) = fun x => G x * φ x := fun G φ => by funext x; rw [one_mul]
  have hmemR : ∀ b : Mx n K → ℂ, Measurable b → (∀ x, ‖b x‖ ≤ 1) → (∀ κ : Kp n, ∀ z, lt κ.1⁻¹ b z = b z) →
      MatrixConvolution₂ μ f (fun x => b x * (Ψ x * ew n s x)) ∈ InducedTranslateSubspace Kp χ Ψ := by
    intro b hb hb1 hbinv
    refine Zf_mem_EE hlin hL χ Ψ f hfI _ c hc (fun r z => b z * lt (κr r).1⁻¹ Ψ z * ew n s z) (fun κ z => ?_) (fun r => ?_)
    · show b ((κ.1⁻¹ : GL (Fin n) K).val * of z) * (Ψ ((κ.1⁻¹ : GL (Fin n) K).val * of z) *
        ew n s ((κ.1⁻¹ : GL (Fin n) K).val * of z)) = _
      rw [ew_mul_left_of_norm_det_eq_one _ (hdetinv κ), show b ((κ.1⁻¹ : GL (Fin n) K).val * of z) = b z from hbinv κ z,
        show Ψ ((κ.1⁻¹ : GL (Fin n) K).val * of z) = lt κ.1⁻¹ Ψ z from rfl, hdec κ z,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    · have := hintf 1 _ (hTr r) b hb hb1
      simpa only [one_mul] using this
  have hmem : MatrixConvolution₂ μ f (fun x => Ψ x * ew n s x) ∈ InducedTranslateSubspace Kp χ Ψ := by
    have := hmemR (fun _ => 1) measurable_const (fun _ => by simp) (fun _ _ => rfl)
    simpa only [one_mul] using this
  have hmemC : ∀ R, MatrixConvolution₂ μ f (fun x => ρ R x * (Ψ x * ew n s x)) ∈ InducedTranslateSubspace Kp χ Ψ := fun R =>
    hmemR (ρ R) (hρm R) (hρ R).2.1 fun κ z => congrFun ((hρ R).2.2 _ ((Kp n).inv_mem κ.2)) z
  rw [localGodementJacquetZeta_eq_embeddedMatrixConvolution, localGodementJacquetZeta_eq_embeddedMatrixConvolution, ← matrixConvolution_eq_embeddedMatrixConvolution]
  refine ⟨hmem, ?_⟩
  funext h
  have hA : Tendsto (fun R => θ (MatrixConvolution₂ μ f (fun x => ρ R x * (Ψ x * ew n s x))) h) atTop
      (𝓝 (θ (MatrixConvolution₂ μ f (fun x => Ψ x * ew n s x)) h)) := by
    refine lim_fd (InducedTranslateSubspace Kp χ Ψ) θ hmemC hmem (fun g => ?_) h
    refine tend_cut ρ (fun R => (hρ R).2.1) hρm hρlim _ _ ?_ (fun x hx => dif_neg hx)
    have := hintf g Ψ hΨ (fun _ => 1) measurable_const (fun _ => by simp)
    simpa only [one_mul, mul_assoc] using this
  have hB : Tendsto (fun R => θ (MatrixConvolution₂ μ f (fun x => ρ R x * (Ψ x * ew n s x))) h) atTop
      (𝓝 (EmbeddedMatrixConvolution μ j (θ f) (fun x => Ψ x * ew n s x) h)) := by
    have hcnv : ∀ R, θ (MatrixConvolution₂ μ f (fun x => ρ R x * (Ψ x * ew n s x))) h =
        ∫ x, ex0 (fun y => θ f (h * j y)) x * (ρ R x * (Ψ x * ew n s x)) ∂muM μ n n := fun R =>
      (hθ f hf).2 _ (inducedTranslateSubspace_le χ 𝒬 hS Ψ hΨ (hmemC R)) _ (cpt_cut (ρ R) (hρ R).1 Ψ hΨc s) (fun g => rfl) h
    simp only [hcnv]
    refine tend_cut ρ (fun R => (hρ R).2.1) hρm hρlim _ _ ?_ (fun x hx => dif_neg hx)
    have := hintθ h (fun _ => 1) measurable_const (fun _ => by simp)
    simpa only [one_mul, mul_assoc] using this
  exact tendsto_nhds_unique hA hB

end GeneralLinearForms.GodementJacquet.ZetaCutoffLimit
