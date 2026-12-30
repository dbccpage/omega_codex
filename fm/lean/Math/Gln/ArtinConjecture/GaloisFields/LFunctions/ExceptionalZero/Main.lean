import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.OfLandauLemma
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.FromLandauLemma
set_option autoImplicit false

theorem ArtinGalois.PW.logDerivBoundOfLandau_holds : ArtinGalois.PW.LogDerivBoundOfLandau := by
  unfold ArtinGalois.PW.LogDerivBoundOfLandau
  exact ArtinGaloisProofs.a4e.main_of_Landau
