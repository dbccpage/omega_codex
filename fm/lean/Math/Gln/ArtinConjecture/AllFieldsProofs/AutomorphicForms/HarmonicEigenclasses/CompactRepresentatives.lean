import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.CompactRepresentativesLemmas
set_option autoImplicit false

theorem ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.cptRepOfL_holds : ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CptRepOfL := by
  unfold ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CptRepOfL ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CptRepL
  intro hNE hP Q _ Uw S A M i cl hcl
  exact ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.CompactRepresentatives.main hP Q M i cl hcl (hNE hP Q Uw S A M)
