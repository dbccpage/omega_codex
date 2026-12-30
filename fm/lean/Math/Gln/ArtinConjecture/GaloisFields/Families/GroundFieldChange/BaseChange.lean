import Gln.ArtinConjecture.GaloisFields.Families.GroundFieldChange.BaseChangeUniqueness
import Gln.ArtinConjecture.GaloisFields.Families.BasePointBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.Families.BasePointBaseChange.PointCompatibility
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.FamilyBaseChangeExistence
open ArtinGalois.Fam ArtinGalois.ReciprocityTheoremAssembly

theorem baseChange_exists_of_unique (hB : PSeedBC) (hU : PUniqH) : ArtinGalois.ReciprocityTheoremAssembly.FamilyBaseChangeExistsUniqueAll := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.FamilyBaseChangeExistsUniqueAll
  intro _
  unfold ArtinGalois.ReciprocityTheoremAssembly.FamilyBaseChangeExistsUnique
  intro fi B Δ D D' A A' L c φ φ' 𝔊 𝔊' 𝓕 𝓕' hg hg' hs hs'
  have hbc : IsCuspidalBaseChange₃ φ φ' := hB B Δ D D' A A' L c φ φ' 𝔊 𝔊' 𝓕 𝓕' fi hg hg' hs hs'
  have ho : 𝓕.χ0.IsOrigin := (((fi.familyAxis B D A c φ hs).2 𝔊 𝓕.can).2 𝓕).1
  have ho' : 𝓕'.χ0.IsOrigin := (((fi.familyAxis B D' A' c φ' hs').2 𝔊' 𝓕'.can).2 𝓕').1
  have h91 := fi.f91 B D c 𝔊 φ 𝓕 D' L (containsBadPlacesAbove_of_above_p hs.2.1) hs'.1 𝓕'.ok.2 φ' hbc (hasU_of_familyThroughAnchor 𝓕') (unr 𝓕') 𝓕'.anc.2.2.2.2.1
  obtain ⟨t₀, ht₀, -⟩ := (h91.2 𝔊' 𝓕'.can).2 𝓕' fun g => by rw [ho.1, ho'.1]; rfl
  exact ⟨t₀, ht₀, fun t hts Z hZ hH => hU B Δ D D' A A' L c φ φ' 𝔊 𝔊' 𝓕 𝓕' fi hg hg' hs hs' t₀ t ht₀ hts Z hZ hH⟩

end ArtinGaloisProofs.FamilyBaseChangeExistence

theorem ArtinGalois.ReciprocityTheoremAssembly.baseChange_exists_holds : ArtinGalois.ReciprocityTheoremAssembly.FamilyBaseChangeExistsUniqueAll :=
  ArtinGaloisProofs.FamilyBaseChangeExistence.baseChange_exists_of_unique ArtinGaloisProofs.FamilyBaseChangeExistence.pSeedBC_holds (ArtinGaloisProofs.FamilyBaseChangeExistence.uniq_of ArtinGaloisProofs.FamilyBaseChangeExistence.basePointCompatible_holds)
