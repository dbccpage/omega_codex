import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.ArtinAndTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CliffordTheory
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.Globalization
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.InducedCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.ExactCyclicLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.FiniteQuotientAverages
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.DiagonalParts
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.InvariantPart
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.DimensionOnePowers
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.Restriction
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.SatakeClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.DescentPigeonhole
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.PairsOfFields
namespace SolubleTowers.M
open SolubleTowers.N
theorem Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
theorem ws : WsA := wsA I Z
theorem xw : ExactLiftsAreWeakLifts := exactLiftsAreWeakLifts_holds I Z
theorem de : DeepEx := deepEx xH art
theorem spt : FamilySpansTotallyComplex := spanT I art strongArtinTotallyComplex_holds xH globL
theorem xv : VirtualRealizationExact := xV I Z spt (recSp Z)
theorem xc : WeakCyclicLiftsExact₂ := xC I Z spt (recSp Z) ac twF ws
theorem xt : WeakTensorProductsExact := weak_tensor_products_exact I Z spt (recSp Z) tpu
theorem exactLiftsInduction_of_converse (hV : SolubleTowers.N.Conv) (hV1 : ConverseTheoremRankOne) : ExactLiftsAllDegrees :=
  qAll (allDescentProperties_of_hypotheses I ws xw syA xc ac mA twF) (gDiag I ws xw syA invU xc xt ac twF art) (allFlatSystemBase_of_hypotheses ws syA art eig monI strongArtinTotallyComplex_holds xv)
    (gEx I ws syA art first_auxiliary_transfer_holds twF de cliffU cliffE invU xw xc) (gMul I ws syA art de invU) (gP I ws syA)
    (g0' I Z ws xw syA xc ac art mA twF eig mtE cmp kp (rtU extA) xv de invU) (gRes I ws xw syA de cliffU xc art ac mA twF)
    (gA I Z ws xw syA xc ac infinitesimalCharArtin_holds (infTc I (TotallyRealFunctoriality.archimedean_input_of_extended_form hx) ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds) twF art ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms equalOrbitSums_holds hV hV1)
    (gCand I ws xw syA de cliffU (splitC I) ac twF art equalOrbitSums_holds) (gT I ws ac twF art) (gPair I ws xw syA xc ac art twF cmp) xt twF cmp ws syA
end SolubleTowers.M
