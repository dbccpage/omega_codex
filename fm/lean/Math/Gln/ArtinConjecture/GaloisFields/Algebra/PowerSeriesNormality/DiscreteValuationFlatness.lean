import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.CoefficientReduction

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinGaloisProofs.PowerSeriesExtensionFlat
open IsLocalRing

theorem ps_flat {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    (φ : A →+* B) [IsLocalHom φ] (hφ : φ.Flat) (h : (maximalIdeal A).map φ = maximalIdeal B) :
    (PowerSeries.map φ).Flat := by
  letI : Algebra A B := φ.toAlgebra
  letI : Algebra (PowerSeries A) (PowerSeries B) := (PowerSeries.map φ).toAlgebra
  have hA : algebraMap A (PowerSeries A) = PowerSeries.C (R := A) := by
    ext a : 1
    ext n
    simp [PowerSeries.coeff_C]
  have hAB2 : algebraMap A (PowerSeries B) = (PowerSeries.C (R := B)).comp φ := by
    ext a : 1
    ext n
    simp [PowerSeries.coeff_C, PowerSeries.algebraMap_apply, RingHom.algebraMap_toAlgebra]
  have hAB : algebraMap A (PowerSeries B) =
      (algebraMap (PowerSeries A) (PowerSeries B)).comp (algebraMap A (PowerSeries A)) := by
    rw [hAB2, hA]
    ext a : 1
    ext n
    simp [PowerSeries.coeff_C, RingHom.algebraMap_toAlgebra, PowerSeries.coeff_map]
  haveI : IsScalarTower A (PowerSeries A) (PowerSeries B) :=
    IsScalarTower.of_algebraMap_eq (fun a => by rw [hAB]; rfl)
  haveI : IsLocalHom (algebraMap A (PowerSeries A)) := ⟨fun a ha => by
    rw [hA, PowerSeries.isUnit_iff_constantCoeff] at ha
    simpa using ha⟩
  haveI : IsLocalHom (algebraMap (PowerSeries A) (PowerSeries B)) := ps_local φ
  haveI : Module.Flat A B := hφ
  haveI : Module.Flat B (PowerSeries B) := ChangeOfWeight.PowerSeriesQuotientDimension.psFlatR B
  have hflat1 : Module.Flat A (PowerSeries B) := Module.Flat.trans A B (PowerSeries B)
  have hle : Ideal.map (algebraMap A (PowerSeries A)) (maximalIdeal A) ≤
      (Ideal.map (algebraMap A (PowerSeries B)) (maximalIdeal A)).comap (algebraMap (PowerSeries A) (PowerSeries B)) :=
    Ideal.map_le_iff_le_comap.mp (le_of_eq (by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]))
  suffices key : (Ideal.quotientMap _ (algebraMap (PowerSeries A) (PowerSeries B)) hle).Flat by
    letI := Ideal.Quotient.algebraQuotientOfLEComap hle
    exact IsLocalRing.flat_of_isScalarTower_of_flat_of_flat_quotient_maximalIdeal_map hflat1
      (RingHom.flat_algebraMap_iff.1 key)
  obtain ⟨eA, heA, heAf⟩ := ps_quot (B := A) ((maximalIdeal A).map (algebraMap A (PowerSeries A)))
    (by rw [hA])
  obtain ⟨eB, heB, heBf⟩ := ps_quot (B := B) ((maximalIdeal A).map (algebraMap A (PowerSeries B)))
    (by rw [hAB2, ← Ideal.map_map, h])
  have hsq : eB.comp (Ideal.quotientMap _ (algebraMap (PowerSeries A) (PowerSeries B)) hle) =
      (PowerSeries.map (ResidueField.map φ)).comp eA := by
    apply Ideal.Quotient.ringHom_ext
    ext f : 1
    simp only [RingHom.comp_apply, Ideal.quotientMap_mk]
    rw [heAf, RingHom.algebraMap_toAlgebra, heBf, ← RingHom.comp_apply, ← PowerSeries.map_comp,
      ← RingHom.comp_apply (PowerSeries.map _), ← PowerSeries.map_comp, ResidueField.map_comp_residue]
  rw [← RingHom.Flat.comp_iff_of_bijective_left heB, hsq]
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective heA) (ps_field_flat _)

theorem map_maximalIdeal_ringEquiv {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (e : R ≃+* S) : (maximalIdeal R).map (e : R →+* S) = maximalIdeal S := by
  have : ((maximalIdeal R).map (e : R →+* S)).IsMaximal := Ideal.map_isMaximal_of_equiv e
  exact IsLocalRing.eq_maximalIdeal this

theorem good_transport {A A' B B' : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
    [IsLocalRing A] [IsLocalRing A'] [IsLocalRing B] [IsLocalRing B']
    (φ : A →+* B) (eA : A' ≃+* A) (eB : B ≃+* B') (ψ : A' →+* B')
    (hψ : ψ = (eB : B →+* B').comp (φ.comp (eA : A' →+* A)))
    (h1 : IsLocalHom φ) (h2 : φ.Flat) (h3 : (maximalIdeal A).map φ = maximalIdeal B) :
    IsLocalHom ψ ∧ ψ.Flat ∧ (maximalIdeal A').map ψ = maximalIdeal B' := by
  subst hψ
  refine ⟨⟨fun a ha => ?_⟩, ?_, ?_⟩
  · simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at ha
    have h4 := (isUnit_map_iff eB _).1 ha
    have h5 := IsLocalHom.map_nonunit _ h4
    exact (isUnit_map_iff eA _).1 h5
  · exact RingHom.Flat.comp (RingHom.Flat.comp (RingHom.Flat.of_bijective eA.bijective) h2)
      (RingHom.Flat.of_bijective eB.bijective)
  · rw [← Ideal.map_map, ← Ideal.map_map, map_maximalIdeal_ringEquiv, h3, map_maximalIdeal_ringEquiv]

theorem isLocalHom_and_injective_of_map_maximalIdeal_eq {O W : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (f : O →+* W)
    (h : (maximalIdeal O).map f = maximalIdeal W) : IsLocalHom f ∧ Function.Injective f := by
  refine ⟨⟨fun a ha => ?_⟩, ?_⟩
  · by_contra hna
    have h1 : a ∈ maximalIdeal O := (mem_maximalIdeal a).2 hna
    have h2 : f a ∈ maximalIdeal W := h ▸ Ideal.mem_map_of_mem f h1
    exact (mem_maximalIdeal _).1 h2 ha
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hm : maximalIdeal W = Ideal.span {f ϖ} := by
      rw [← h, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
    have hne : f ϖ ≠ 0 := by
      intro h0
      apply IsDiscreteValuationRing.not_a_field W
      rw [hm, h0, Ideal.span_singleton_eq_bot]
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
    rw [map_mul, map_pow] at ha
    rcases mul_eq_zero.1 ha with h0 | h0
    · exact (u.isUnit.map f).ne_zero h0
    · exact hne (pow_eq_zero_iff'.1 h0).1

theorem flat_of_injective_of_isDiscreteValuationRing {O W : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing W] [IsDomain W] (f : O →+* W) (hf : Function.Injective f) : f.Flat := by
  letI := f.toAlgebra
  haveI : Module.IsTorsionFree O W := by
    refine ⟨fun r hr m m' hmm => ?_⟩
    have hr0 : f r ≠ 0 := fun h0 => hr.ne_zero (hf (by rw [h0, map_zero]))
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] at hmm
    exact mul_left_cancel₀ hr0 hmm
  show Module.Flat O W
  infer_instance

end ArtinGaloisProofs.PowerSeriesExtensionFlat
