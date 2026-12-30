import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.CompactEigenformModel
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation
open ArtinGalois.HarmonicCochainModel
theorem cptEigRepL_holds : ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CptEigRepL := by
  unfold ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CptEigRepL
  intro hNE hP3 Q _ Uw S A M i cl hcl x hx
  exact ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CompactEigenRepresentative.main hNE hP3 Q Uw S A M i cl hcl x hx
end ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation
