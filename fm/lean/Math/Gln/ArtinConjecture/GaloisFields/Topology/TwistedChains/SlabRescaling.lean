import Gln.ArtinConjecture.GaloisFields.Topology.TwistedChains.RescalingIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedSlabComparison
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble

theorem twistedChainSlabIntegral_holds : TwistedChainSlabIntegral := by
  intro K _ _ N X o b c ch hS hF D hD f hfc hfi hfs
  obtain ⟨hF1, hF2, hF3⟩ := hF
  have hκ := kap_pos X b
  have hκk := kap_pow X b
  set κ := Setup.adet b ^ ((1 : ℝ) / (N * Fintype.card X.Φ)) with hκdef
  set e := scE X κ hκ.ne' with he
  have he_apply : ∀ z : X.Z, e z = (κ • z.1, z.2) := fun z => rfl
  have hcone : ∀ y : X.H, κ • y ∈ X.cone ↔ y ∈ X.cone := fun y =>
    ⟨fun h => by
      have := ArtinGaloisProofs.z6quo.smul_cone X (inv_pos.2 hκ) h
      rwa [smul_smul, inv_mul_cancel₀ hκ.ne', one_smul] at this,
     fun h => ArtinGaloisProofs.z6quo.smul_cone X hκ h⟩
  have hD' : X.IsStrictFundamentalDomain (e ⁻¹' D) := by
    refine ⟨hD.1.preimage e.measurable, fun z hz => (hcone z.1).1 (hD.2.1 (e z) hz), fun z hz => ?_⟩
    have h1 : ∀ g : GL (Fin N) K, ((X.act g z.1, iK K N g • z.2) ∈ e ⁻¹' D ↔
        (X.act g (κ • z.1), iK K N g • z.2) ∈ D) := by
      intro g
      rw [Set.mem_preimage, he_apply, ArtinGaloisProofs.z6eta.act_smul]
    exact (existsUnique_congr h1).2 (hD.2.2 (κ • z.1, z.2) ((hcone z.1).2 hz))
  have key := hF3 (e ⁻¹' D) hD' (fun z => f (e z))
    (fun a => (hfc a).comp (continuous_const_smul κ).continuousOn fun y hy => (hcone y).2 hy)
    (fun g z => by
      show f (κ • X.act g z.1, iK K N g • z.2) = f (κ • z.1, z.2)
      rw [← ArtinGaloisProofs.z6eta.act_smul]
      exact hfi g (κ • z.1, z.2))
    (fun z hz => by
      obtain ⟨v, hv0, hl, hlt⟩ := hz
      exact hfs (e z) ⟨v, hv0, hl, by rw [he_apply, twistedNormalizedLength_smul hκ]; exact hlt⟩)
  have hT : twistedSlab X b (e ⁻¹' D) = e ⁻¹' X.slab D := by
    ext z
    simp only [twistedSlab, Setup.slab, Set.mem_ofPred_eq, Set.mem_preimage, he_apply, Setup.m]
    rw [dete_smul_eq_pow_mul, hκk, ArtinGaloisProofs.z6quo.adelicDet_mul₄]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> nlinarith
  rw [hT] at key
  have hR : ∫ z in e ⁻¹' X.slab D, f (e z) * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ =
      ∫ z in X.slab D, f z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ := by
    have h1 := setIntZ hκ (fun z => f z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ))) (X.slab D)
    have hr0 : (κ : ℂ) ^ (N * Fintype.card X.Φ * N) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hκ.ne')
    have e2 : (fun z => f (e z) * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ))) =
        fun z => (κ : ℂ) ^ (N * Fintype.card X.Φ * N) * (f (e z) * (X.detProduct₂ (e z).1 : ℂ) ^ (-(N : ℂ))) := by
      funext z
      rw [he_apply, det_smul_cpow_neg]
      field_simp
    rw [e2, integral_const_mul]
    rw [← he] at h1
    rw [h1, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
  rw [hR] at key
  rw [← key]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  congr 1
  have hmeas : Measurable fun y => X.detProduct₂ y * Setup.adet (X.tag σ).out :=
    (ArtinGaloisProofs.z6quo.continuous_dete₂ X).measurable.mul_const _
  have hSm : MeasurableSet (X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧
      X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1}) :=
    (ArtinGaloisProofs.SlabIntegralUnfolding.openSimplexCone_meas X σ).inter ((measurableSet_le measurable_const hmeas).inter (measurableSet_le hmeas measurable_const))
  have hpre : ((κ • ·) ⁻¹' (X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧
      X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1}) : Set X.H) =
      X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet ((X.tag σ).out * b) ∧
        X.detProduct₂ y * Setup.adet ((X.tag σ).out * b) ≤ Real.exp 1} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, smul_mem_openSimplexCone_iff hκ]
    rw [dete_smul_eq_pow_mul, hκk, ArtinGaloisProofs.z6quo.adelicDet_mul₄]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> nlinarith
  have h2 := setIntH hκ (fun y => f (y, X.tag σ)) _ hSm
  rw [hpre] at h2
  exact h2.symm

end ArtinGaloisProofs.TwistedSlabComparison
