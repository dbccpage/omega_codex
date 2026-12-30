import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionNormalMain
set_option autoImplicit false

theorem ArtinGalois.ReciprocityTheoremAssembly.powerSeriesCompletionNormal_holds : ArtinGalois.ReciprocityTheoremAssembly.PowerSeriesCompletionNormal := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.PowerSeriesCompletionNormal
  intro hB p _ O _ _ m J 𝔮 _ h
  subst h
  exact ArtinGaloisProofs.NormalRetract.main hB O m J
