import Gln.ArtinConjecture.GaloisFields.Families.ModelComparison.CohomologyComparison
set_option autoImplicit false

theorem ArtinGalois.Fam.finiteModelOfEmbedding_holds : ArtinGalois.Fam.FiniteModelOfEmbedding := by
  unfold ArtinGalois.Fam.FiniteModelOfEmbedding
  intro h1 h2
  exact ArtinGaloisProofs.ProductLevelCohomologyComparison.asm (ArtinGaloisProofs.ProductLevelCohomologyComparison.productLevelCohomologyEmbedding_of h1 h2)
