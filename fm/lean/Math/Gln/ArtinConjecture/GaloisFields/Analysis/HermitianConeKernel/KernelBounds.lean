import Gln.ArtinConjecture.GaloisFields.Analysis.HermitianConeKernel.PolynomialRightBound
set_option autoImplicit false
open Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder Classical
noncomputable section
namespace ArtinGaloisProofs.z6ker
open ArtinGalois.Z

theorem kerBdS : ArtinGalois.ConeSegmentHomotopy.KerBdS := by
  unfold ArtinGalois.ConeSegmentHomotopy.KerBdS ForallSetups
  intro K _ _ N X
  obtain ⟨n, R, hQ⟩ := Q_poly X
  choose D1 hD1 using fun σ b a => cl_eval' (E := X.H) (Pm := X.H) (R σ b a)
  choose D2 hD2 using fun σ b a => cl_eval' (E := X.H) (Pm := X.H × X.H) (R σ b a)
  obtain ⟨Dd, hDd⟩ := cl_eval' (E := X.H) (Pm := X.H × X.H) (ArtinGaloisProofs.GindikinIntegralSplit.detPolynomial N)
  set P1 : ℕ := N * Fintype.card X.Φ * n + ∑ σ, ∑ b, ∑ a, D1 σ b a
  set P2 : ℕ := N * Fintype.card X.Φ * (n + 1) + ∑ _σ : X.Φ, Dd + ∑ σ, ∑ b, ∑ a, D2 σ b a
  set P3 : ℕ := N * Fintype.card X.Φ
  refine ⟨P1 + P2 + P3, fun s x₀ hx₀ => ?_⟩
  obtain ⟨ρ, hρ, hsub⟩ := nbhd X hx₀
  have hB : IsCompact (Metric.closedBall x₀ ρ) := isCompact_closedBall x₀ ρ
  obtain ⟨c, hc, hk1⟩ := norm_iteratedFDeriv_kc_left_le X s hB hsub
  obtain ⟨C0, hC00, h0⟩ := hk1 0
  have h0' : ∀ y ∈ Metric.closedBall x₀ ρ, ∀ x' ∈ X.cone, ‖ArtinGalois.ConeSegmentHomotopy.kc X s y x'‖ ≤
      C0 * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) := fun y hy x' hx' => by
    have := h0 y hy x' hx'
    rwa [norm_iteratedFDeriv_zero, pow_zero, mul_one] at this
  obtain ⟨C2, hC2, b2⟩ := coneKernel_bd2 X s hDd hB hsub hC00 h0'
  obtain ⟨CQ2, hCQ2, bQ2⟩ := Q_bd2 X hQ hDd hD2 hB hsub
  refine ⟨c, hc, fun k => ?_⟩
  obtain ⟨C1, hC1, b1⟩ := hk1 k
  obtain ⟨C3, hC3, b3⟩ := norm_iteratedFDeriv_du_le X hB hsub k
  obtain ⟨CQ, hCQ, bQ⟩ := Q_bd X hQ hD1 hB hsub k
  set Ct : ℝ := C1 + C2 + C3 + CQ + CQ2
  have hle1 : C1 ≤ Ct := by simp only [Ct]; linarith
  have hle2 : C2 ≤ Ct := by simp only [Ct]; linarith
  have hle3 : C3 ≤ Ct := by simp only [Ct]; linarith
  have hle4 : CQ ≤ Ct := by simp only [Ct]; linarith
  have hle5 : CQ2 ≤ Ct := by simp only [Ct]; linarith
  refine ⟨Ct, k + (∑ _σ : X.Φ, Dd + 1), ?_⟩
  filter_upwards [Metric.ball_mem_nhds x₀ hρ] with x hx x' hx'
  have hxB : x ∈ Metric.closedBall x₀ ρ := Metric.ball_subset_closedBall hx
  have hW := wt_one X x'
  have hS := one_le_sz X x'
  have hdp := ArtinGaloisProofs.z6quo.coneDeterminant_pos_of_mem X hx'
  have hA : 0 ≤ X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) :=
    mul_nonneg (Real.rpow_nonneg hdp.le _) (Real.exp_pos _).le
  have hWk : (1 + ‖x'‖) ^ k ≤ (1 + ‖x'‖) ^ (k + (∑ _σ : X.Φ, Dd + 1)) := pow_le_pow_right₀ hW (by omega)
  have hWk2 : (1 + ‖x'‖) ^ (∑ _σ : X.Φ, Dd + 1) ≤ (1 + ‖x'‖) ^ (k + (∑ _σ : X.Φ, Dd + 1)) :=
    pow_le_pow_right₀ hW (by omega)
  have hS1 : X.sz x' ^ P1 ≤ X.sz x' ^ (P1 + P2 + P3) := pow_le_pow_right₀ hS (by omega)
  have hS2 : X.sz x' ^ P2 ≤ X.sz x' ^ (P1 + P2 + P3) := pow_le_pow_right₀ hS (by omega)
  have hS3 : X.sz x' ^ P3 ≤ X.sz x' ^ (P1 + P2 + P3) := pow_le_pow_right₀ hS (by omega)
  refine ⟨?_, ?_, ?_, fun b b' => ⟨?_, ?_⟩⟩
  · calc _ ≤ C1 * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * (1 + ‖x'‖) ^ k := b1 x hxB x' hx'
      _ = C1 * (X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * (1 + ‖x'‖) ^ k := by ring
      _ ≤ Ct * (X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) *
          (1 + ‖x'‖) ^ (k + (∑ _σ : X.Φ, Dd + 1)) := by gcongr
      _ = _ := by ring
  · calc _ ≤ C2 * X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) * X.sz x' ^ P3 *
          (1 + ‖x'‖) ^ (∑ _σ : X.Φ, Dd + 1) := b2 x hxB x' hx'
      _ = C2 * (X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * X.sz x' ^ P3 *
          (1 + ‖x'‖) ^ (∑ _σ : X.Φ, Dd + 1) := by ring
      _ ≤ Ct * (X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * X.sz x' ^ (P1 + P2 + P3) *
          (1 + ‖x'‖) ^ (k + (∑ _σ : X.Φ, Dd + 1)) := by gcongr
      _ = _ := by ring
  · intro w σ i j
    exact (b3 x hxB x' w σ i j).trans (by gcongr)
  · exact (bQ x hxB x' hx' b b').trans (by gcongr)
  · exact (bQ2 x hxB x' hx' b b').trans (by gcongr)

end ArtinGaloisProofs.z6ker
