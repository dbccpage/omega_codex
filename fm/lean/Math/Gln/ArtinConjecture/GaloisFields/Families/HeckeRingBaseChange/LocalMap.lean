import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemLemmas
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.Main
set_option autoImplicit false
open ArtinSoluble IsLocalRing
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.ModelBaseChange

theorem loc_of_int {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A']
    [IsLocalRing R] [IsLocalRing R'] [IsLocalRing A] [IsLocalRing A']
    (i : R →+* A) (i' : R' →+* A') (hi : i.IsIntegral) (hi' : i'.IsIntegral) (σ : R' →+* R) (hσ : IsLocalHom σ)
    (β : A' →+* A) (hc : β.comp i' = i.comp σ) : IsLocalHom β := by
  have h1 : (maximalIdeal A).comap i = maximalIdeal R := by
    have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' i hi (maximalIdeal A)
    exact IsLocalRing.eq_maximalIdeal this
  have h2 : (maximalIdeal R).comap σ = maximalIdeal R' := by
    ext x
    simp only [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    exact ⟨fun h hu => h (hu.map σ), fun h hu => h (isUnit_of_map_unit σ x hu)⟩
  have h3 : ((maximalIdeal A).comap β).comap i' = maximalIdeal R' := by
    rw [Ideal.comap_comap, hc, ← Ideal.comap_comap, h1, h2]
  have hP : ((maximalIdeal A).comap β).IsMaximal := by
    have : ((maximalIdeal A).comap β).IsPrime := Ideal.comap_isPrime β (maximalIdeal A)
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' i' hi' _ ?_
    rw [h3]; exact maximalIdeal.isMaximal R'
  have h4 := IsLocalRing.eq_maximalIdeal hP
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have : a ∈ (maximalIdeal A).comap β := by rw [h4]; exact (mem_maximalIdeal a).2 hna
  exact (mem_maximalIdeal _).1 (Ideal.mem_comap.1 this) ha

variable {B : ArtinGalois.Fam.Base} [ArtinGalois.Fam.CanP] {D : ArtinGalois.Fam.Datum B} {c : ArtinGalois.Fam.Coef B} {𝔊 : ArtinGalois.Fam.Loci D c}
  {φ0 : RamanujanSelberg.G D.K D.N → ℂ}

theorem TT_int (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) : Algebra.IsIntegral (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.TT := by
  constructor
  have h1 : (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.A).IsIntegral :=
    (RingHom.finite_algebraMap.2 𝓕.fin).to_isIntegral
  have h0 : Algebra.IsIntegral 𝓕.A 𝓕.TT :=
    inferInstanceAs (Algebra.IsIntegral 𝓕.A (integralClosure 𝓕.A (FractionRing 𝓕.A)))
  have h2 : (algebraMap 𝓕.A 𝓕.TT).IsIntegral := algebraMap_isIntegral_iff.2 h0
  exact RingHom.IsIntegral.trans _ _ h1 h2

theorem isIntegral_sW (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) : (𝓕.sW).IsIntegral := by
  have := TT_int 𝓕
  let cm := (Algebra.TensorProduct.comm (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (ArtinGalois.Fam.SrW D c) 𝓕.TT).toRingEquiv
  have e : 𝓕.sW = cm.toRingHom.comp (algebraMap (ArtinGalois.Fam.SrW D c) (ArtinGalois.Fam.SrW D c ⊗[ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c] 𝓕.TT)) := by
    ext s
    show (1 : 𝓕.TT) ⊗ₜ[ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c] s = cm (s ⊗ₜ[ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c] (1 : 𝓕.TT))
    simp [cm]
  rw [e]
  exact RingHom.IsIntegral.trans _ _ (algebraMap_isIntegral_iff.2 inferInstance)
    (RingHom.isIntegral_of_surjective _ cm.surjective)

end ArtinGaloisProofs.ModelBaseChange
