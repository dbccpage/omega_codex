import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.FiniteComponents
set_option autoImplicit false

theorem ArtinGalois.TopN3.nLocEx2_holds : ArtinGalois.TopN3.NLocEx2 := by
  unfold ArtinGalois.TopN3.NLocEx2
  exact fun hX L2 => ArtinGaloisProofs.FinitePlaceComponents.locEx hX (ArtinGaloisProofs.FormLocalComponentsFinite.vecSat L2)
