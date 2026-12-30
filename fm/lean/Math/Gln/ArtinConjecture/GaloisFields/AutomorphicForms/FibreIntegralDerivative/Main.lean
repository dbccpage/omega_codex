import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FibreIntegralDerivative.NormalisedBounds
set_option autoImplicit false
set_option maxHeartbeats 1600000
open NumberField Matrix Complex MeasureTheory
open scoped Classical ContDiff ComplexOrder Nat
noncomputable section
namespace ArtinGaloisProofs.FiberIntegralDerivative
open ArtinGalois.Z ArtinGalois.ConeSegmentHomotopy ArtinGaloisProofs.t8inj

theorem main : ArtinGalois.ConeSegmentHomotopy.KernelWedgeLeibnizPointwise := by
  unfold ArtinGalois.ConeSegmentHomotopy.KernelWedgeLeibnizPointwise
  intro hKB hGI K _ _ N X M
  obtain ⟨PK, hPK⟩ := hKB K N X
  obtain ⟨r0, hr0⟩ := hGI K N X (2 * PK + M + 1)
  refine ⟨2 * PK + M + 1, r0, fun s hs m Ω hΩ hGr a x hx v => ?_⟩
  obtain ⟨c, hc, hk⟩ := hPK s x hx
  obtain ⟨C, L, hev⟩ := hk 0
  obtain ⟨hg0, CΩ1, LΩ1, hΩ1e⟩ := hGr a x hx
  obtain ⟨CΩ0, LΩ0, hΩ0e⟩ := hg0 0
  obtain ⟨C4, hC40, hduy⟩ := exists_hasFDerivAt_du_snd_bound X x
  have hΩa := hΩ a
  have hCp : 0 ≤ max C 0 := le_max_right _ _
  have hCo : 0 ≤ max CΩ0 0 + max CΩ1 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have Bd := fun (x' : X.H) (hx' : x' ∈ X.cone) (b : X.δ) =>
    have F := facts X s Ω a hev.self_of_nhds hΩ0e.self_of_nhds hΩ1e.self_of_nhds hx'
    normalised_factor_bounds X (s := s) (PK := PK) (M := M) Ω a hΩa hx hx' hCp hCo hC40
      (mul_nonneg (Real.rpow_nonneg (coneDeterminant_pos X hx').le _) (Real.exp_pos _).le) F.1 F.2.1 F.2.2.1 F.2.2.2.1
      F.2.2.2.2.1 F.2.2.2.2.2.1 F.2.2.2.2.2.2 (fun w σ a' b' => hduy w σ a' b' x') b
  have hWm0 : 0 ≤ ∑ k', ‖AppendedPairVectors X v k'‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc2 : 0 < c / 2 := half_pos hc
  have hD0 : 0 ≤ ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ := norm_nonneg _
  have hw : ∀ x' ∈ X.cone, 0 ≤ X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i) := fun x' hx' =>
    mul_nonneg (Real.rpow_nonneg (coneDeterminant_pos X hx').le _) (Real.exp_pos _).le
  have hS : ∀ x', 0 ≤ X.sz x' := fun x' => zero_le_one.trans (one_le_sz' X x')
  have hρ : ∀ x' : X.H, 0 ≤ 1 + ‖x'‖ := fun x' => by positivity
  have hfin : ∀ x' ∈ X.cone, 0 ≤ X.sz x' ^ (2 * PK + M + 1) * X.detProduct₂ x' ^ s.re *
      Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i) := fun x' hx' =>
    mul_nonneg (mul_nonneg (pow_nonneg (hS x') _) (Real.rpow_nonneg (coneDeterminant_pos X hx').le _)) (Real.exp_pos _).le
  have hKA : 0 ≤ max C 0 ^ (Fintype.card X.ι + 2) *
      ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ := by positivity
  have hKA' : 0 ≤ max C 0 ^ 2 * (Fintype.card X.ι * ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ *
      (max C 0 + C4) ^ Fintype.card X.ι) + ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ *
      (max C 0 + C4) ^ Fintype.card X.ι * (2 * max C 0 ^ 2) := by positivity
  have nn : ∀ x' ∈ X.cone, ∀ (K0 : ℝ) (e1 e2 : ℕ), 0 ≤ K0 →
      0 ≤ K0 * (X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * X.sz x' ^ e1 * (1 + ‖x'‖) ^ e2 :=
    fun x' hx' K0 e1 e2 h0 => mul_nonneg (mul_nonneg (mul_nonneg h0 (hw x' hx')) (pow_nonneg (hS x') _))
      (pow_nonneg (hρ x') _)
  have nn2 : ∀ x' : X.H, ∀ (K0 : ℝ) (e1 e2 : ℕ), 0 ≤ K0 → 0 ≤ K0 * X.sz x' ^ e1 * (1 + ‖x'‖) ^ e2 :=
    fun x' K0 e1 e2 h0 => mul_nonneg (mul_nonneg h0 (pow_nonneg (hS x') _)) (pow_nonneg (hρ x') _)
  have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  refine ⟨?_, c / 2, hc2, fun j x' b => cG X m j * KernelWedgeComponent X s Ω a b (x, x') (VectorsWithOneRemoved X v j), ?_, ?_, ?_⟩
  ·
    obtain ⟨KI, hKI⟩ : ∃ KI : ℝ, ∀ x' ∈ X.cone, ‖kernelIntegrand X s (raw X (dΩ X Ω)) x a v x'‖ ≤
        KI * (X.sz x' ^ (2 * PK + M + 1) * X.detProduct₂ x' ^ s.re * Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i)) := by
      refine ⟨(‖((((Fintype.card X.ι).factorial * (m + 1).factorial : ℕ) : ℂ))⁻¹‖ * Fintype.card X.δ *
          (Fintype.card X.ι + (m + 1)) ! * (max C 0 ^ (Fintype.card X.ι + 2) *
            ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖) * (((m : ℝ) + 1) * (max CΩ0 0 + max CΩ1 0)) *
          (∑ k', ‖AppendedPairVectors X v k'‖) ^ (Fintype.card X.ι + (m + 1))) *
          ((L + Fintype.card X.ι + (LΩ0 + LΩ1)) ! * (2 / c) ^ (L + Fintype.card X.ι + (LΩ0 + LΩ1)) *
            Real.exp (c / 2)), fun x' hx' => ?_⟩
      refine (finish X hx' hc s.re (2 * PK + M + 1) (L + Fintype.card X.ι + (LΩ0 + LΩ1))
        (K0 := ‖((((Fintype.card X.ι).factorial * (m + 1).factorial : ℕ) : ℂ))⁻¹‖ * Fintype.card X.δ *
          (Fintype.card X.ι + (m + 1)) ! * (max C 0 ^ (Fintype.card X.ι + 2) *
            ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖) * (((m : ℝ) + 1) * (max CΩ0 0 + max CΩ1 0)) *
          (∑ k', ‖AppendedPairVectors X v k'‖) ^ (Fintype.card X.ι + (m + 1))) (by positivity) ?_).trans (le_of_eq (by ring))
      have hR0 : 0 ≤ (‖((((Fintype.card X.ι).factorial * (m + 1).factorial : ℕ) : ℂ))⁻¹‖ * Fintype.card X.δ *
          (Fintype.card X.ι + (m + 1)) ! * (max C 0 ^ (Fintype.card X.ι + 2) *
            ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖) * (((m : ℝ) + 1) * (max CΩ0 0 + max CΩ1 0)) *
          (∑ k', ‖AppendedPairVectors X v k'‖) ^ (Fintype.card X.ι + (m + 1))) *
          ((X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) *
            (X.sz x' ^ (2 * PK + M + 1) * (1 + ‖x'‖) ^ (L + Fintype.card X.ι + (LΩ0 + LΩ1)))) :=
        mul_nonneg (by positivity) (mul_nonneg (hw x' hx') (mul_nonneg (pow_nonneg (hS x') _) (pow_nonneg (hρ x') _)))
      refine (pi_norm_le_iff_of_nonneg hR0).2 fun b => ?_
      obtain ⟨hA, -, -, -, hB2⟩ := Bd x' hx' b
      rw [kernelIntegrand_eq_kernelWedgeComponent X s (dΩ X Ω) a hx hx' v b, norm_mul]
      refine (mul_le_mul_of_nonneg_left (norm_kernelWedgeComponent_le X s (dΩ X Ω) a b (x, x') (nn x' hx' _ _ _ hKA)
        (nn2 x' _ _ _ (mul_nonneg hm1 hCo)) hWm0 hA hB2 (AppendedPairVectors X v) (norm_Wn_le_sum_norm_Wn X v)) (norm_nonneg _)).trans (le_of_eq ?_)
      ring
    refine Integrable.mono' ((hr0 s.re (c / 2) hs hc2).const_mul KI) ?_ ?_
    · have hcont : ContinuousOn (kernelIntegrand X s (raw X (dΩ X Ω)) x a v) X.cone := by
        refine ContinuousOn.congr (f := fun x' b => ((((Fintype.card X.ι).factorial * (m + 1).factorial : ℕ) : ℂ))⁻¹ *
          KernelWedgeComponent X s (dΩ X Ω) a b (x, x') (AppendedPairVectors X v)) ?_ ?_
        · exact continuousOn_pi.2 fun b => continuousOn_const.mul (Sfd_cont X s Ω a hΩa b hx _)
        · intro x' hx'
          funext b
          exact kernelIntegrand_eq_kernelWedgeComponent X s (dΩ X Ω) a hx hx' v b
      exact hcont.aestronglyMeasurable (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).measurableSet
    · exact (ae_restrict_iff' (ArtinGaloisProofs.StabilizerFiniteness.cone_open X).measurableSet).2 (Filter.Eventually.of_forall hKI)
  · intro j x' hx'
    exact (contDiffAt_pi.2 fun b => contDiffAt_const.mul ((contDiffAt_one_Sf_apply X s Ω a hΩa b ⟨hx, hx'⟩ _).comp x'
      (contDiffAt_const.prodMk contDiffAt_id))).contDiffWithinAt
  · intro j
    set E := L + Fintype.card X.ι + (LΩ0 + LΩ1) with hE
    set Ka := E ! * (2 / c) ^ E * Real.exp (c / 2) with hKa
    have hKa0 : 0 ≤ Ka := by positivity
    set K0G := ‖cG X m j‖ * Fintype.card X.δ * (Fintype.card X.ι + m) ! * (max C 0 ^ (Fintype.card X.ι + 2) *
      ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖) * (max CΩ0 0 + max CΩ1 0) *
        (∑ k', ‖AppendedPairVectors X v k'‖) ^ (Fintype.card X.ι + m) with hK0G
    set K0D := ‖cG X m j‖ * Fintype.card X.δ * (Fintype.card X.ι + m) ! *
      ((max C 0 ^ 2 * (Fintype.card X.ι * ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ *
        (max C 0 + C4) ^ Fintype.card X.ι) + ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ *
        (max C 0 + C4) ^ Fintype.card X.ι * (2 * max C 0 ^ 2)) * (max CΩ0 0 + max CΩ1 0) +
        max C 0 ^ (Fintype.card X.ι + 2) * ‖(detContinuousAlternating : (X.ι → ℂ) [⋀^Fin (Fintype.card X.ι)]→L[ℝ] ℂ)‖ *
          (max CΩ0 0 + max CΩ1 0)) * (∑ k', ‖AppendedPairVectors X v k'‖) ^ (Fintype.card X.ι + m) with hK0D
    have hK0G0 : 0 ≤ K0G := by positivity
    have hK0D0 : 0 ≤ K0D := by positivity
    refine ⟨K0G * Ka + K0D * Ka, fun x' hx' => ?_⟩
    have hwx := hw x' hx'
    have hT0 : 0 ≤ X.sz x' ^ (2 * PK + M + 1) * X.detProduct₂ x' ^ s.re * Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i) :=
      hfin x' hx'
    have hR0 : ∀ K0 : ℝ, 0 ≤ K0 → 0 ≤ K0 * ((X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) *
        (X.sz x' ^ (2 * PK + M + 1) * (1 + ‖x'‖) ^ E)) := fun K0 h0 =>
      mul_nonneg h0 (mul_nonneg hwx (mul_nonneg (pow_nonneg (hS x') _) (pow_nonneg (hρ x') _)))
    have hGd : DifferentiableAt ℝ (fun y' b => cG X m j * KernelWedgeComponent X s Ω a b (x, y') (VectorsWithOneRemoved X v j)) x' :=
      differentiableAt_pi.2 fun b => (differentiableAt_const _).mul (differentiableAt_Sf_right X s Ω a hΩa b ⟨hx, hx'⟩ _)
    constructor
    · have h1 := finish X hx' hc s.re (2 * PK + M + 1) E hK0G0 (Y := ‖fun b => cG X m j * KernelWedgeComponent X s Ω a b (x, x')
          (VectorsWithOneRemoved X v j)‖) (by
        refine (pi_norm_le_iff_of_nonneg (hR0 K0G hK0G0)).2 fun b => ?_
        obtain ⟨hA, -, hB, -, -⟩ := Bd x' hx' b
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left (norm_kernelWedgeComponent_le X s Ω a b (x, x') (nn x' hx' _ _ _ hKA)
          (nn2 x' _ _ _ hCo) hWm0 hA hB (VectorsWithOneRemoved X v j) (norm_Wj_le_sum_norm_Wn X v j)) (norm_nonneg _)).trans (le_of_eq ?_)
        simp only [hK0G, hE]
        ring)
      refine h1.trans ?_
      nlinarith [mul_nonneg (mul_nonneg hK0D0 hKa0) hT0]
    · have hKD := finish X hx' hc s.re (2 * PK + M + 1) E hK0D0 (le_refl (K0D * ((X.detProduct₂ x' ^ s.re *
          Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) * (X.sz x' ^ (2 * PK + M + 1) * (1 + ‖x'‖) ^ E))))
      have hKn : 0 ≤ (K0G * Ka + K0D * Ka) * X.sz x' ^ (2 * PK + M + 1) * X.detProduct₂ x' ^ s.re *
          Real.exp (-(c / 2) * ∑ σ, ∑ i, x' σ i i) := by
        have h1 := mul_nonneg (mul_nonneg hK0G0 hKa0) hT0
        have h2 := mul_nonneg (mul_nonneg hK0D0 hKa0) hT0
        nlinarith [h1, h2]
      refine ContinuousLinearMap.opNorm_le_bound _ hKn fun h => ?_
      have hb : ‖fderiv ℝ (fun y' b => cG X m j * KernelWedgeComponent X s Ω a b (x, y') (VectorsWithOneRemoved X v j)) x' h‖ ≤
          K0D * ((X.detProduct₂ x' ^ s.re * Real.exp (-c * ∑ σ, ∑ i, x' σ i i)) *
            (X.sz x' ^ (2 * PK + M + 1) * (1 + ‖x'‖) ^ E)) * ‖h‖ := by
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg (hR0 K0D hK0D0) (norm_nonneg _))).2 fun b => ?_
        rw [fderiv_pi_apply X hGd, fderiv_const_mul (differentiableAt_Sf_right X s Ω a hΩa b ⟨hx, hx'⟩ _)]
        change ‖cG X m j * fderiv ℝ (fun y' => KernelWedgeComponent X s Ω a b (x, y') (VectorsWithOneRemoved X v j)) x' h‖ ≤ _
        obtain ⟨hA, hA', hB, hB', -⟩ := Bd x' hx' b
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left (Sfd_bd X s Ω a hΩa b ⟨hx, hx'⟩ h (nn x' hx' _ _ _ hKA)
          (nn2 x' _ _ _ hCo) (mul_nonneg (nn x' hx' _ _ _ hKA') (norm_nonneg h))
          (mul_nonneg (nn2 x' _ _ _ hCo) (norm_nonneg h)) hWm0 hA hB (hA' h) (hB' h) (VectorsWithOneRemoved X v j) (norm_Wj_le_sum_norm_Wn X v j))
          (norm_nonneg _)).trans (le_of_eq ?_)
        simp only [hK0D, hE]
        ring
      refine hb.trans ?_
      refine mul_le_mul_of_nonneg_right (hKD.trans ?_) (norm_nonneg _)
      nlinarith [mul_nonneg (mul_nonneg hK0G0 hKa0) hT0]
  · intro x' hx'
    exact ident X s Ω a hΩa hx hx' v

end ArtinGaloisProofs.FiberIntegralDerivative

theorem ArtinGalois.ConeSegmentHomotopy.kernelWedgeLeibnizPointwise_holds : ArtinGalois.ConeSegmentHomotopy.KernelWedgeLeibnizPointwise := ArtinGaloisProofs.FiberIntegralDerivative.main
