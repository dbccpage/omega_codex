import Gln.ArtinConjecture.GaloisFields.Families.SystemOverGroundFields.Construction
import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.CoordinatesAndPlaces
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CoherentFamilySystem
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum CanP)

theorem familySystemExistsAll_of_baseChange (hmbc : BaseChangeMapOnModels) : FamilySystemExistsAll := by
  intro _ hF hS hsk _ hcoord hfam hax h111 henl hbc B Δ D₀ A₀ hgr hD₀ hset hrec
  obtain ⟨I, ⟨sk⟩⟩ := hsk hF B Δ D₀ A₀ hgr hD₀
  let H : Hy B Δ := ⟨hF, hS, hcoord, hfam, hax, h111, henl, hbc, hset, hrec, hmbc, m_coord_holds, placeConjugateToSequenceLimit_holds⟩
  exact ⟨GroundFieldSystem H sk, ⟨GroundFieldSystemRealisation H sk⟩⟩
end ArtinGaloisProofs.CoherentFamilySystem
