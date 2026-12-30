import Gln.ArtinConjecture.GaloisFields.Families.Embedding.Part01
set_option autoImplicit false

theorem ArtinGalois.Fam.cohomologyEmbeddingOfParts_holds : ArtinGalois.Fam.CohomologyEmbeddingOfParts := by
  unfold ArtinGalois.Fam.CohomologyEmbeddingOfParts
  intro hL hQ hN hM
  exact ArtinGaloisProofs.embwr.twistedCohomologyEmbedding_of₂ hL hQ hN hM
