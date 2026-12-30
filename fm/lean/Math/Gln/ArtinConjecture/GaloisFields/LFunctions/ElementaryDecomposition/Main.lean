import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryDecomposition.Decomposition
set_option autoImplicit false
open MeasureTheory Matrix

theorem ArtinGalois.LocalZetaUnfolding.hsF_holds : ArtinGalois.LocalZetaUnfolding.HsF := by
  unfold ArtinGalois.LocalZetaUnfolding.HsF
  intro x n D φ _ hφ g
  exact ArtinGaloisProofs.z6dec.hsF_main x n D φ hφ g

theorem ArtinGalois.LocalZetaUnfolding.dec_holds : ArtinGalois.LocalZetaUnfolding.Dec := by
  unfold ArtinGalois.LocalZetaUnfolding.Dec
  intro x n D φ hn hφ
  exact ArtinGaloisProofs.z6dec.dec_main x n D φ hn hφ
