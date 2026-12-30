import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupEmbeddings.LocalEmbeddings
set_option autoImplicit false

theorem ArtinGalois.Fam.EmbeddingPlaces.n_join_holds : ArtinGalois.Fam.EmbeddingPlaces.N_join :=
  fun hP hD => ArtinGaloisProofs.EmbeddingPlaces.lEmb_of hP hD
