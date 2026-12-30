import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.Defs
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.Main
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DeformationModelRings
open ArtinSoluble.Main

theorem inj_aux (hF : FamilyTheorems) (hApi : ArtinGalois.Fam.FamilyThroughAnchorTheorems) {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {c : ArtinGalois.Fam.Coef B}
    {𝔊 : ArtinGalois.Fam.Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) : Function.Injective 𝓕.toW := by
  obtain ⟨H, C, rfl, h0, -⟩ := hF.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -⟩ := (hApi B D c H C 𝓕.can h0).2 φ0 𝓕
  have h80 := hF.f8_0 _ _ _ _ _ 𝓕
  rw [injective_iff_map_eq_zero]
  intro t ht
  by_contra hne
  obtain ⟨χ, x, Fs, hA, hx⟩ := hs t hne
  obtain ⟨X, hX, -⟩ := h80.2.2.2.2.1 χ x hA.1
  have h1 := hX.1 t
  rw [ht, map_zero] at h1
  exact hx ((ArtinGalois.Fam.cstQ B.p).injective (h1.symm.trans (map_zero _).symm))

theorem wInj_of_automorphicInputs (hI : ArtinGalois.Fam.AutomorphicInputs) : HeckeToWeightInjective := fun G hF =>
  inj_aux hF (ArtinGalois.Fam.n_ApiFake_holds hF.up hI ArtinGalois.Fam.coefficientRingProperties_holds (ArtinGalois.Fam.weightRingImplication_holds ArtinGalois.Fam.coefficientRingProperties_holds)) G.fam

end ArtinGaloisProofs.DeformationModelRings
