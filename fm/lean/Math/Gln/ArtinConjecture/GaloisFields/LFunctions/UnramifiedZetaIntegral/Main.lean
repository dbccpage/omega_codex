import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedZetaIntegral.SeriesConvergence
import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedZetaIntegral.LocalLFactor
set_option autoImplicit false

theorem ArtinGalois.HeckeEigenStandardLevel.sphSer_holds : ArtinGalois.HeckeEigenStandardLevel.SphSer := by
  unfold ArtinGalois.HeckeEigenStandardLevel.SphSer
  exact fun K _ _ N => ArtinGaloisProofs.z6sph.sphSer_aux K N

theorem ArtinGalois.HeckeEigenStandardLevel.locUnr_holds : ArtinGalois.HeckeEigenStandardLevel.LocUnr := ArtinGaloisProofs.z6sph.locUnr_aux
