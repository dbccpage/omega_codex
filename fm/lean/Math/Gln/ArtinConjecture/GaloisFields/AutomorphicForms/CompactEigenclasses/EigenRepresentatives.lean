import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CompactEigenclasses.EigenRepresentativesModel
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
theorem cptEigRep_holds : ArtinGalois.HarmonicCochainModel.CptEigRep := by
  unfold ArtinGalois.HarmonicCochainModel.CptEigRep
  intro hNE hP3 B D Uw S A M i cl hcl x hx
  exact ArtinGaloisProofs.CompactEigenRepresentative.main hNE hP3 D Uw S A M i cl hcl x hx
end ArtinGalois.HarmonicCochainModel
