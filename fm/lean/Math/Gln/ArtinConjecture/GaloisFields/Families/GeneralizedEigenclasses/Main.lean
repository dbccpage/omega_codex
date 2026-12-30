import Gln.ArtinConjecture.GaloisFields.Families.GeneralizedEigenclasses.HeckeCommutation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
set_option autoImplicit false
open NumberField ArtinSoluble ArtinSoluble.Z
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.GeneralizedEigenclassMatrices
open ArtinGalois.Z ArtinGalois.ZZ

theorem plsOut : PlaceOutsideStableSet := by
  intro K _ S hS v w hv hw hw'
  obtain ⟨v', hv', hw2⟩ := hw'
  have h : ArtinGalois.Data.LieOverSamePlace K v.ideal v'.ideal := by
    unfold ArtinGalois.Data.LieOverSamePlace
    rw [← hw, ← hw2]
  obtain ⟨g, hg, hgv⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F K v.ideal v'.ideal h
  have hg' : g⁻¹ ∈ K.fixingSubgroup := inv_mem hg
  have : g⁻¹ • v' = v := by
    ext1
    rw [QPlace.smul_ideal, hgv, inv_smul_smul]
  exact hv (this ▸ hS _ hg' _ hv')

theorem generalizedEigenclasses_of_heckeComm_of_core (hH : HeckeComm) (hC : Core) : ScalarTowerHidaElementExists := generalizedEigenclasses_of_place_of_heckeComm_of_core plsOut hH hC
end ArtinGalois.GeneralizedEigenclassMatrices
