import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.NiceLFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.BaseChangeFromConverse
import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.GL2
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
namespace GT.H
open BaseChangeAndInduction BaseChangeAndInduction.Main RankinSelbergTheory.Main

theorem asmNice : AsmNice := fun hAr =>
  haveI : Fact AutomorphicRepresentationsGL.CharCusp := ⟨AutomorphicRepresentationsGL.charCusp⟩
  niceG ai2 p1 wOps glob exponentBounds_holds AutomorphicTensorProduct.places fe (g1I gammaComparisonOverExtensions_holds glob) (rankinSelbergEulerProduct_of_analytic sha part ent localFactorsHaveNoPoles_holds) datumEulerProductConverges_proof epsUnr hAr
    (QuadraticBaseChangeDatum.nonsplit_local_factors glob exponentBounds_holds) (qOut glob) (inducedPairNoPole_holds glob AutomorphicTensorProduct.places)

theorem baseChangeOfNiceness_holds : BaseChangeOfNiceness := fun hNm hDat hCen hNice =>
  haveI : Fact AutomorphicRepresentationsGL.CharCusp := ⟨AutomorphicRepresentationsGL.charCusp⟩
  quadraticBaseChangeGL2Exists_of_core glob isobaricStrongMultiplicityOne_holds₂ QuadraticBaseChangeDatum.splitInf
    (coreG converseTheorem_holds psc glob exponentBounds_holds uniW ThetaCharacterExistence.thetaEx (ThetaCharacterExistence.datOK_of_glob_of_expF glob exponentBounds_holds) hNm hDat hCen hNice)
end GT.H
