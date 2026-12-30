import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.UnramifiedTestFunctions.UnramifiedFamilies
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.UnramifiedTestFunctions.WhittakerMean
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakePowerSums.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalFamily.Main
namespace ArtinSoluble.X.Fr.Out

theorem KMean0T_holds : ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity.KMean0T :=
  fun a b F k _ _ _ _ _ G Q c d n sp s μ p l t dg _ => KMean0_holds a b F k G Q c d n sp s μ p l t dg

theorem split_testFunctions_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sx.LocalOutsideSplitNormalisedClaim :=
  ArtinGalois.ConditionalImplications.localOutsideSplitOfSatake_holds ArtinGalois.AutomorphicHeckeAnalysis.SatM.kSat_holds (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.kFam2_holds UnrFamSt_holds) KMean0T_holds

end ArtinSoluble.X.Fr.Out
