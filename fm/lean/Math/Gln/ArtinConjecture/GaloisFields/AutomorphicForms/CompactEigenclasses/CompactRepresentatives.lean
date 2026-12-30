import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.CompactRepresentatives
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CompactEigenclasses.ParabolicVanishing
set_option autoImplicit false

theorem ArtinGalois.HarmonicCochainModel.cptRepOf_holds : ArtinGalois.HarmonicCochainModel.CptRepOf := by
  unfold ArtinGalois.HarmonicCochainModel.CptRepOf ArtinGalois.HarmonicCochainModel.CptRep
  intro hNE hP B D Uw S A M i cl hcl
  exact ArtinGaloisProofs.GeneralisedEigenspaceInverse.main hP D M i cl hcl (hNE hP D Uw S A M)
