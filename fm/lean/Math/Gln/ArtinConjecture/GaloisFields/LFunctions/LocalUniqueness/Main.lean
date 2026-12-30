import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalUniqueness.InertExistence
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalUniqueness.SplitExistence
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.LocalUniquenessOfSpecial.locUniqQ_holds : ArtinGalois.AutomorphicHeckeAnalysis.LocalUniquenessOfSpecial.LocUniqQ := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalUniquenessOfSpecial.LocUniqQ
  intro hSp
  exact ArtinGaloisProofs.LocalDataUniqueness.main_of (ArtinGaloisProofs.LocalDataUniqueness.exI hSp) (ArtinGaloisProofs.LocalDataUniqueness.exS hSp)
