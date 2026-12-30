import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConfigurationCount.Count
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LevelAndConductorCount
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.L4.configurationCountOfArtinConductor_holds : ArtinGalois.AutomorphicHeckeAnalysis.L4.ConfigurationCountOfArtinConductor := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L4.ConfigurationCountOfArtinConductor ArtinGalois.AutomorphicHeckeAnalysis.L4.ConfCnt
  intro _ hF hT k _ _ k' L K _ _ hS T r Sg x S s hX
  exact ArtinGaloisProofs.TwistConductorCount.main hT hF T s hX
