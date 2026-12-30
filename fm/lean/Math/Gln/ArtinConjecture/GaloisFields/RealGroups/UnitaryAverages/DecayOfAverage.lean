import Gln.ArtinConjecture.GaloisFields.RealGroups.UnitaryAverages.TranslateDerivatives
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ArtinGaloisProofs.AverageDecay
open ArtinGaloisProofs.DerivativeWordDecay (ComplexMatrixSpace₂ GLs OrthogonalGroupIntegral contDiffOn_Gf isOpen_GL borelSpace_realOrthogonalGroup orthogonalGroup_compactSpace orthogonalToComplexMatrix)
open ArtinGaloisProofs.UnitaryAverageTestFunction (uBorel u_compact u_det)
open ArtinGaloisProofs.a5_l2cmp (mnorm_nonneg)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

theorem decay_phiAvg (κ : ℕ) (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) (ν : Measure (ComplexUnitaryGroup N))
    (α : ComplexUnitaryGroup N → ℂ) (v Φ : ComplexMatrixSpace₂ N → ℂ) (hN : 0 < N) (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν)
    (hα : Continuous α) (hv : ContDiffOn ℝ ∞ v (GLs N)) (hΦ : ArtinGalois.EllipticWhittakerLocal.PhiOf μ v Φ)
    (hD : ArtinGalois.EllipticWhittakerLocal.Decay κ Φ) : ArtinGalois.EllipticWhittakerLocal.Decay κ (ArtinGalois.EllipticWhittakerLocal.PhiAvg ν α Φ) := by
  intro j
  obtain ⟨C, hC⟩ := hD j
  obtain ⟨A, hA⟩ := (isCompact_univ (X := ComplexUnitaryGroup N)).exists_bound_of_continuousOn hα.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_univ (X := ComplexUnitaryGroup N)).exists_bound_of_continuousOn
    (f := TkL (N := N)) (by exact continuous_unitaryConjCLM.continuousOn)
  obtain ⟨c0, hc0, hcmp⟩ := ArtinGalois.EllipticWhittakerLocal.normComparison_holds N (Set.range (fun k : ComplexUnitaryGroup N => (k : ComplexMatrixSpace₂ N)))
    (isCompact_range continuous_subtype_val) (by rintro _ ⟨k, rfl⟩; exact u_det k)
  refine ⟨max A 0 * (max C 0 * c0 ^ (-(κ : ℝ))) * max B 0 ^ j, fun s hs => ?_⟩
  obtain ⟨g, hg, -, hgs⟩ := ArtinGalois.EllipticWhittakerLocal.hilbertNinetyUnitDetClaim_holds N s hs
  have ha : ContDiffOn ℝ ∞ (OrthogonalGroupIntegral μ v g) (GLs N) := contDiffOn_Gf μ hv hg
  have hV : {Y : ComplexMatrixSpace₂ N | IsUnit (1 + Y).det} ∈ 𝓝 (0 : ComplexMatrixSpace₂ N) :=
    (isOpen_GL.preimage (continuous_const.add continuous_id)).mem_nhds (by simp)
  have hev : (fun Y : ComplexMatrixSpace₂ N => ArtinGalois.EllipticWhittakerLocal.PhiAvg ν α Φ ((1 + Y)⁻¹ * s * (1 + Y).map conj)) =ᶠ[𝓝 0]
      fun Y => ∫ k, OrthogonalGroupIntegral μ v g ((1 + Y) * (k : ComplexMatrixSpace₂ N)) * α k ∂ν := by
    filter_upwards [hV] with Y hY
    unfold ArtinGalois.EllipticWhittakerLocal.PhiAvg
    refine integral_congr_ae (.of_forall fun k => ?_)
    have hu : IsUnit ((1 + Y) * (k : ComplexMatrixSpace₂ N)).det := by rw [det_mul]; exact hY.mul (u_det k)
    show Φ _ * α k = OrthogonalGroupIntegral μ v g ((1 + Y) * k) * α k
    rw [← ki hΦ hg hu, hgs, Matrix.mul_inv_rev, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
  have hswap := swap_iter ν isOpen_GL (fun (k : ComplexUnitaryGroup N) (M : ComplexMatrixSpace₂ N) => OrthogonalGroupIntegral μ v g (M * (k : ComplexMatrixSpace₂ N))) α hα
    (fun k => ha.comp ((UnitaryRightMulEquiv k : ComplexMatrixSpace₂ N →L[ℝ] ComplexMatrixSpace₂ N).contDiff.contDiffOn) fun M hM => by
      show IsUnit (M * (k : ComplexMatrixSpace₂ N)).det
      rw [det_mul]; exact hM.mul (u_det k)) (continuousOn_iteratedFDeriv_comp_mul_unitary ha) j 1 (by simp [GLs])
  have hk : ∀ k : ComplexUnitaryGroup N, ‖α k • iteratedFDeriv ℝ j (fun M => OrthogonalGroupIntegral μ v g (M * k)) 1‖ ≤
      max A 0 * (max C 0 * c0 ^ (-(κ : ℝ))) * max B 0 ^ j * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ)) := by
    intro k
    set sk := (k : ComplexMatrixSpace₂ N)⁻¹ * s * (k : ComplexMatrixSpace₂ N).map conj with hsk_def
    have hsk : sk * sk.map conj = 1 := sk_unit k hs
    have hev2 : (fun Y : ComplexMatrixSpace₂ N => OrthogonalGroupIntegral μ v g ((1 + Y) * k)) =ᶠ[𝓝 0]
        ((fun Y : ComplexMatrixSpace₂ N => Φ ((1 + Y)⁻¹ * sk * (1 + Y).map conj)) ∘ (UnitaryConjugationEquiv k)) := by
      filter_upwards [hV] with Y hY
      have hu : IsUnit ((1 + Y) * (k : ComplexMatrixSpace₂ N)).det := by rw [det_mul]; exact hY.mul (u_det k)
      have hfac : (1 + Y) * (k : ComplexMatrixSpace₂ N) = k * (1 + UnitaryConjugationEquiv k Y) := by
        rw [unitaryConj_apply, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, u_ss' k,
          Matrix.one_mul, Matrix.add_mul, Matrix.one_mul]
      show OrthogonalGroupIntegral μ v g ((1 + Y) * k) = Φ ((1 + UnitaryConjugationEquiv k Y)⁻¹ * sk * (1 + UnitaryConjugationEquiv k Y).map conj)
      rw [← ki hΦ hg hu, hgs, hfac, Matrix.mul_inv_rev, Matrix.map_mul, hsk_def]
      simp only [Matrix.mul_assoc]
    have t1 : iteratedFDeriv ℝ j (fun M => OrthogonalGroupIntegral μ v g (M * k)) 1 =
        iteratedFDeriv ℝ j (fun Y : ComplexMatrixSpace₂ N => OrthogonalGroupIntegral μ v g ((1 + Y) * k)) 0 := by
      have h := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun M : ComplexMatrixSpace₂ N => OrthogonalGroupIntegral μ v g (M * k)) j 1 0
      rw [add_zero] at h
      exact h.symm
    have t3 : iteratedFDeriv ℝ j ((fun Y : ComplexMatrixSpace₂ N => Φ ((1 + Y)⁻¹ * sk * (1 + Y).map conj)) ∘ (UnitaryConjugationEquiv k)) 0 =
        (iteratedFDeriv ℝ j (fun Y : ComplexMatrixSpace₂ N => Φ ((1 + Y)⁻¹ * sk * (1 + Y).map conj)) 0).compContinuousLinearMap
          (fun _ => TkL k) := by
      have h := (UnitaryConjugationEquiv k).iteratedFDerivWithin_comp_right (fun Y : ComplexMatrixSpace₂ N => Φ ((1 + Y)⁻¹ * sk * (1 + Y).map conj))
        uniqueDiffOn_univ (Set.mem_univ (UnitaryConjugationEquiv k 0)) j
      have hz : UnitaryConjugationEquiv k 0 = 0 := by rw [unitaryConj_apply]; simp
      rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, hz] at h
      exact h
    rw [t1, (hev2.iteratedFDeriv ℝ j).eq_of_nhds, t3]
    refine (ContinuousMultilinearMap.opNorm_smul_le _ _).trans ?_
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ j (fun Y : ComplexMatrixSpace₂ N => Φ ((1 + Y)⁻¹ * sk * (1 + Y).map conj)) 0)
      (fun _ : Fin j => TkL k)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have h2 := hC sk hsk
    have hm : c0 * ArtinGalois.KA.entrywiseNorm s ≤ ArtinGalois.KA.entrywiseNorm sk := hcmp (k : ComplexMatrixSpace₂ N) ⟨k, rfl⟩ s
    have hkp : 0 < c0 * ArtinGalois.KA.entrywiseNorm s := mul_pos hc0 (mnorm_pos hN hs)
    have h3 : ArtinGalois.KA.entrywiseNorm sk ^ (-(κ : ℝ)) ≤ (c0 * ArtinGalois.KA.entrywiseNorm s) ^ (-(κ : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hkp hm (neg_nonpos.2 (Nat.cast_nonneg κ))
    have h4 : ‖α k‖ ≤ max A 0 := (hA k (Set.mem_univ k)).trans (le_max_left _ _)
    have h5 : ‖TkL k‖ ^ j ≤ max B 0 ^ j :=
      pow_le_pow_left₀ (norm_nonneg _) ((hB k (Set.mem_univ k)).trans (le_max_left _ _)) j
    have h6 : C * ArtinGalois.KA.entrywiseNorm sk ^ (-(κ : ℝ)) ≤
        max C 0 * (c0 ^ (-(κ : ℝ)) * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))) := by
      rw [← Real.mul_rpow hc0.le (mnorm_nonneg s)]
      exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (mnorm_nonneg _) _)).trans
        (mul_le_mul_of_nonneg_left h3 (le_max_right _ _))
    have h7 : 0 ≤ max C 0 * (c0 ^ (-(κ : ℝ)) * ArtinGalois.KA.entrywiseNorm s ^ (-(κ : ℝ))) :=
      mul_nonneg (le_max_right _ _) (mul_nonneg (Real.rpow_nonneg hc0.le _) (Real.rpow_nonneg (mnorm_nonneg _) _))
    refine le_trans (mul_le_mul h4 (h1.trans (mul_le_mul (h2.trans h6) h5 (by positivity) h7))
      (norm_nonneg _) (le_max_right _ _)) (le_of_eq ?_)
    ring
  have t0 := iteratedFDeriv_comp_add_left (𝕜 := ℝ)
    (f := fun M : ComplexMatrixSpace₂ N => ∫ k, OrthogonalGroupIntegral μ v g (M * (k : ComplexMatrixSpace₂ N)) * α k ∂ν) j 1 0
  rw [add_zero] at t0
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, t0, hswap]
  refine (norm_integral_le_of_norm_le_const (.of_forall hk)).trans (le_of_eq ?_)
  simp

end ArtinGaloisProofs.AverageDecay
