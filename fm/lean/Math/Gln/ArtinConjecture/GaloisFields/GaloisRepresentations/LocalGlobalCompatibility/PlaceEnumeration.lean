import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.PlaceData
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.PlacesByCosets
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open LocalCorrespondence (lf)
open ArtinGalois.Fam

theorem plcEnum : ArtinGalois.Fam.CompatibilityAboveP.PlacesAbovePEnumeration := by
  unfold ArtinGalois.Fam.CompatibilityAboveP.PlacesAbovePEnumeration
  intro B D A _ v hv i hi j P _
  letI : Algebra D.K ↥(D.K ⊔ A.M) :=
    (IntermediateField.inclusion (le_sup_left : D.K ≤ D.K ⊔ A.M)).toRingHom.toAlgebra
  have hd := place_data A v hv i hi
  choose e s he hdeg hq hsK hov using hd
  have hc : ∀ w, ∃ a, (A.t a)⁻¹ * s w ∈ Gal (D.K ⊔ A.M) := fun w => A.cos.2.2 _ (hsK w)
  choose f hf using hc
  have hinj : Function.Injective f := by
    intro w w' hww
    apply Subtype.ext
    apply place_eq (e w) (e w') (i.comp (s w : Qb →+* Qb)) (i.comp (s w' : Qb →+* Qb)) (hov w) (hov w')
    intro x
    have h1 := hf w
    rw [hww] at h1
    have hm : (s w)⁻¹ * s w' ∈ Gal (D.K ⊔ A.M) := by
      have := mul_mem (inv_mem h1) (hf w')
      simpa [mul_assoc] using this
    have h3 := apply_eq hm x
    simp only [RingHom.comp_apply]
    exact congrArg i h3.symm
  have hfd := ArtinGalois.Fam.HeckeWeakInduction.compositumDegreeEqP_holds B D A
  obtain ⟨hfin, hsum⟩ := ArtinGalois.Fam.LocalInductionOfCharacter.lDeg_holds D.K (D.K ⊔ A.M) le_sup_left hfd.1 v
  have hs := hsum e he
  have : Finite {w : RamanujanSelberg.Pl ↥(D.K ⊔ A.M) // w.under (𝓞 D.K) = v} := hfin.to_subtype
  let _ := Fintype.ofFinite {w : RamanujanSelberg.Pl ↥(D.K ⊔ A.M) // w.under (𝓞 D.K) = v}
  simp only [hdeg] at hs
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hfd.2] at hs
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by rw [hs, Fintype.card_fin]⟩
  let z := (Equiv.ofBijective f hbij).symm
  have hz : ∀ a, f (z a) = a := fun a => (Equiv.ofBijective f hbij).apply_symm_apply a
  refine ⟨z, fun a => e (z a), fun a => s (z a), fun a => ⟨he _, hdeg _, hq _, hsK _, ?_, hov _⟩⟩
  have := hf (z a)
  rwa [hz a] at this

end ArtinGaloisProofs.PlacesByCosets

theorem ArtinGalois.Fam.CompatibilityAboveP.plcEnum_holds : ArtinGalois.Fam.CompatibilityAboveP.PlacesAbovePEnumeration := ArtinGaloisProofs.PlacesByCosets.plcEnum
