import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.PoissonSummation.IntegrandMeasurable

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoissonZetaIntegralBound
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability (P P_one haar)

theorem main : WeightedSupNormZetaIntegralBound := by
  intro 𝕜 _ _ _ μ ι _ n σ hμ hσ
  have hH := haar (n := n) μ
  have hσ' : 0 ≤ σ - ((n : ℝ) + 1) / 2 := by linarith
  set D : ℝ := ((n.factorial : ℝ) ^ dd 𝕜) ^ (σ - ((n : ℝ) + 1) / 2) with hD
  set Q : ℕ := ⌈((n * dd 𝕜 : ℕ) : ℝ) * (σ - ((n : ℝ) + 1) / 2)⌉₊ with hQ
  set P0 : ℕ := Module.finrank ℝ (Mx n 𝕜) + 1 with hP0
  have hD0 : 0 ≤ D := by positivity
  refine ⟨Q + P0, (D * ∫ x : Mx n 𝕜, (P x ^ P0)⁻¹ ∂muM μ n n) ^ Fintype.card ι, fun Ψ m B K hΨ hm hB hK s hs => ?_⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 1)
  have hB0 : ∀ i, 0 ≤ B i := fun i => (by positivity : (0 : ℝ) ≤ ‖Ψ i 0‖ * (1 + ‖(0 : Mx n 𝕜)‖) ^ (Q + P0)).trans (hB i 0)
  have hz : (s - ((n : ℂ) + 1) / 2).re = σ - ((n : ℝ) + 1) / 2 := by simp [hs]
  have hp : ∀ x : Mx n 𝕜, 0 < P x := fun x => by linarith [P_one x]
  have bound : ∀ X : ι → Mx n 𝕜, ‖ZIi Ψ m s X‖ ≤ K * ∏ i, (B i * D * (P (X i) ^ P0)⁻¹) := by
    intro X
    have hr : 0 ≤ ∏ i, (B i * D * (P (X i) ^ P0)⁻¹) := Finset.prod_nonneg fun i _ => by
      have := hB0 i; have := hp (X i); positivity
    by_cases h : ∀ i, IsUnit (of (X i))
    · unfold ZIi
      rw [dif_pos h, norm_mul, norm_mul, norm_prod, norm_prod, mul_right_comm, ← Finset.prod_mul_distrib, mul_comm]
      refine mul_le_mul (hK _) (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_) (Finset.prod_nonneg fun i _ => by positivity) hK0
      have h1 : ‖Ψ i (X i)‖ * P (X i) ^ (Q + P0) ≤ B i := hB i (X i)
      have h2 := mp_bd _ hσ' _ hz (X i) ((Matrix.isUnit_iff_isUnit_det _).1 (h i)).ne_zero
      have h3 := hp (X i)
      calc ‖Ψ i (X i)‖ * ‖mp (of (X i)).det (s - ((n : ℂ) + 1) / 2)‖ ≤ ‖Ψ i (X i)‖ * (D * P (X i) ^ Q) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = ‖Ψ i (X i)‖ * P (X i) ^ (Q + P0) * (D * (P (X i) ^ P0)⁻¹) := by rw [pow_add]; field_simp
        _ ≤ B i * (D * (P (X i) ^ P0)⁻¹) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    · unfold ZIi
      rw [dif_neg h, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg hK0 hr
  have hG : Integrable (fun X : ι → Mx n 𝕜 => K * ∏ i, (B i * D * (P (X i) ^ P0)⁻¹)) (Measure.pi fun _ : ι => muM μ n n) :=
    (Integrable.fintype_prod (f := fun i (x : Mx n 𝕜) => B i * D * (P x ^ P0)⁻¹) fun i => (g_int μ).const_mul _).const_mul K
  refine ⟨hG.mono' (meas Ψ hΨ m hm s).aestronglyMeasurable (Eventually.of_forall bound), ?_⟩
  unfold ArchimedeanZetaIntegral₃
  refine (norm_integral_le_of_norm_le hG (Eventually.of_forall bound)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i (x : Mx n 𝕜) => B i * D * (P x ^ P0)⁻¹)]
  simp only [integral_const_mul, mul_assoc]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  ring

end GeneralLinearForms.Proofs₂.PoissonZetaIntegralBound
