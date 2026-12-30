import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.TowerSide
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.FiniteFloors
import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.Statements
import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.OftenStatement
import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.Assembly
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.PowerSumData
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.PowerSumStatement
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.ConclusionPart04
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.SatakeExponentBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.FiniteFunctionReduction
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.FromLandauLemma
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.LandauLemma
import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.SatakeShape
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.TwistNormalisation
import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.InducedCase
import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.Approximation
import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.HankelTransform
import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.LFunctions.VerticalStripBounds.FinitePlaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.VerticalStripBounds.GoodMembers
import Gln.ArtinConjecture.GaloisFields.LFunctions.EnlargingPlaces.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerComparison.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.Convergence
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.NormalizedTwists
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.EulerProductIdentity
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.PlacesWithDegree
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.UnramifiedFromSatake
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusEigenvalueBound.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.Conclusion
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.FormCount
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.CoefficientBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.PolynomialBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.NormSquareBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.InducedMajorant
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.Main
import Gln.ArtinConjecture.GaloisFields.Analysis.LandauLemma.LogarithmicDerivative
import Gln.ArtinConjecture.GaloisFields.LFunctions.LowerBounds.NearExceptionalZero
import Gln.ArtinConjecture.GaloisFields.LFunctions.LowerBounds.EdgeBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelberg.GeneralCase
import Gln.ArtinConjecture.GaloisFields.Assembly.LocalTheory.ConductorBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.MemberShape.Main
import Gln.ArtinConjecture.GaloisFields.Families.Counting.Main02
import Gln.ArtinConjecture.GaloisFields.Assembly.TowerData.Main
import Gln.ArtinConjecture.GaloisFields.Assembly.TowerData.Reduction
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairingSeries.ComparisonVariant
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairingSeries.FinitelyManyPlaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairingSeries.Shift
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairingSeries.Continuations
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairingSeries.Normalisation
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.Main
import Gln.ArtinConjecture.GaloisFields.Assembly.InducedRepresentations.InducedFromBorel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Existence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigensystemFiniteness.Main
import Gln.ArtinConjecture.GaloisFields.NumberFields.Places.NormCount
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.LocalFactorBounds
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.MeanConclusion

set_option autoImplicit false

namespace ArtinGalois.OftenGoodEnlargement

set_option maxHeartbeats 800000

theorem a1Side_holds : ArtinGalois.OftenGoodEnlargement.A1Side := by
  intro hSubgroupTreeOfCharts hMain hMS hCT hE2p hA12 htemperedMember hRankinSelbergFinitePart hyp269 hDC hEps hNP hSMO hCD hCE hDCond hLoc hCW hMCW hE22
    hLocalMeanDerivativesVanish hLocalMomentBound hK51 hE1 hFam hyp243 hB41 hMSp hBTZ hHT hBr hL1D hOne hCTw hTwN hLRS hOrth
  have h13 : ArtinGalois.TwistedNonvanishingTowers₂.TowerMembersOftenGood := ArtinGalois.InducedOftenGood.oftenGoodOfStandardInputs_holds hSubgroupTreeOfCharts hMain hMS hCT hE2p hA12 htemperedMember hRankinSelbergFinitePart hyp269 hDC hEps hNP hSMO
    hCD hCE hDCond hLoc hCW hMCW hE22
  have h13H : ArtinGalois.TwistedNonvanishingTowers₂.InducedOftenGoodPrimeRank := ArtinGalois.OftenGoodFiniteFloors.oftenGoodOfFloorFinite_holds ArtinGalois.AutomorphyLiftingGlobalData.floorFin_holds h13
  have hGE : ArtinGalois.TwistedNonvanishingTowers₂.GoodEnlarge' := ArtinGalois.PAN.goodEnlargeN_holds hSubgroupTreeOfCharts hMS
  have hA3 : ArtinGalois.PW.CompactGroupMomentBounds := ArtinGalois.GaussianLocalMoments.compactGroupLemmaOfMoments_holds hLocalMeanDerivativesVanish hLocalMomentBound
  have hq2 : ArtinGalois.PW.UniformLocalLanglandsBridge := ArtinGalois.EulerProductComparison.uniformLocalLanglandsBridgeAssembly_holds (ArtinGalois.EulerProductComparison.rankinSelberg_log_convergence hSubgroupTreeOfCharts) (ArtinGalois.EulerProductComparison.rankinSelberg_normalized_twists hSubgroupTreeOfCharts)
    (ArtinGalois.EulerProductComparison.rankinSelberg_euler_product_identity hSubgroupTreeOfCharts hNP) (ArtinGalois.EulerProductComparison.eulerComparisonOfExponentBound_holds hSubgroupTreeOfCharts hMSp hNP) ArtinGalois.EulerProductComparison.i5_holds (ArtinGalois.EulerProductComparison.unramified_from_satake hSubgroupTreeOfCharts hCD) hSubgroupTreeOfCharts hL1D
  have hMSd := ArtinGalois.PW.mSdN2_holds hSubgroupTreeOfCharts hMSp hMS hNP
  have hA4 : ArtinGalois.PW.A4true := ArtinGalois.PW.rankinSelbergAssemblyReduced_holds ArtinGalois.PW.rankStarCountOfInput_holds ArtinGalois.PW.continuationOfExponentData_holds ArtinGalois.PW.firstEstimateOfUniformBridge_holds ArtinGalois.PW.secondEstimateOfBridge_holds
    ArtinGalois.PW.majorantOfRankinSelberg_holds (ArtinGalois.PW.logDerivBoundOfLandau_holds ArtinGalois.LandauGramTools.landauLogDerivative_holds) ArtinGalois.PW.secondPartOfFirstPart_holds ArtinGalois.PW.brumleyBoundOfUniformComparison_holds hq2
    (ArtinGalois.PW.rankinSelbergGrowthOfInputs_holds hSubgroupTreeOfCharts) (ArtinGalois.PW.continuationComparisonOfBridge_holds hq2 hSubgroupTreeOfCharts hL1D) hB41 hMSd.1 hMSd.2 hMSp hSubgroupTreeOfCharts hMS hBTZ hHT hBr hL1D
    hOne hCTw hCD
  have hG1 : ArtinGalois.PW.G1true := ArtinGalois.PW.g1trueF_holds (ArtinGalois.PAN.memShapeN_holds hSubgroupTreeOfCharts hMain)
  have hOT : ArtinGalois.PW.OftenTrue := ArtinGalois.OftenGoodConclusion.oftenTrueN2_holds hSubgroupTreeOfCharts hCD ArtinGalois.AutomorphyLiftingGlobalData.floorFin_holds h13H hE1 hFam
  have hEW : ArtinGalois.PW.PrimeRankTowerEstimates := ArtinGalois.PAN.towerEstimatesOfParts_holds ArtinGalois.PW.placeNormCount_holds hA3 hA4 hK51 hG1 hOT
  have hBr102 : ArtinGalois.PW.Bridge102 := ArtinGalois.PW.bridge102J3_holds ArtinGalois.PW.pairingFinitelyManyPlaces_holds ArtinGalois.PW.pairingShift_holds ArtinGalois.PW.pairingContinuationsAgree_holds
    ArtinGalois.PW.normalisationBoundsOfTwist_holds hTwN hLRS hOrth ArtinGalois.Pair.adj_holds hMS hCD hSubgroupTreeOfCharts hMSd.1
  exact ⟨h13, h13H, hGE, ArtinGalois.InducedPrimeRankCase.cmBaseFieldCondition_holds hEW ArtinGalois.PAN.abstractEstimatesOfTower_holds hyp243 hBr102 ArtinGalois.InducedPrimeRankCase.twistEx_holds⟩

end ArtinGalois.OftenGoodEnlargement
