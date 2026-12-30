import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.RetractData.FiniteLevelAssembly
set_option autoImplicit false

theorem ArtinGalois.Fam.retractOfHeckeMatchingCriterion_holds : ArtinGalois.Fam.RetractOfHeckeMatchingCriterion := by
  unfold ArtinGalois.Fam.RetractOfHeckeMatchingCriterion
  intro hops h2 _ hOF _ _ hRc
  exact ArtinGaloisProofs.RetractFromCohomologyInjection.main hops h2 hOF hRc
