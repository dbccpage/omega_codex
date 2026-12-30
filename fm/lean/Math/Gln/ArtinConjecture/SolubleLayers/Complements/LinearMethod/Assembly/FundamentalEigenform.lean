import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Assembly.Automorphic
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.ZetaOperator.FundamentalEigenform
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace ArtinSoluble
theorem L.Op.fundEigen_proof : type_of% (@_root_.ArtinSoluble.L.Op.fundEigen_type _) := by
  chain% [
    ArtinSoluble.L.FE.indep_holds, ArtinSoluble.L.FE.labelledCapsHomologous_holds, ArtinSoluble.X.Z4.deRhamCompactRepresentative_holds, ArtinGalois.AutZ.archimedeanIntegralFormula_holds,
    ArtinGalois.TFan.pFanRays_holds, ArtinGalois.Z.capPoincareDuality_holds, ArtinGalois.Z.s0_holds, ArtinGalois.LabelledCapChange.hadamardShortLatticeVectorsSubspace_holds,
    ArtinGalois.FundamentalChainEigenclass.comp_holds, ArtinGalois.FundamentalChainEigenclass.conjStd_holds, ArtinGalois.FundamentalChainEigenclass.fundEigenJ_holds, ArtinGalois.FundamentalChainEigenclass.hasEigenJ_holds,
    ArtinGalois.FundamentalChainEigenclass.setupEx_holds, ArtinGalois.FineFundamentalChainCap.labelledCapOfFine_holds, ArtinGalois.FineFundamentalChainCap.orbitCombinatorics_support_holds, ArtinGalois.FineFundamentalChainCap.fineFundJ_holds,
    ArtinGalois.FundamentalChainSplit.relCycle_holds, ArtinGalois.FundamentalChainSplit.truncCpt_holds, ArtinGalois.FundamentalChainSplit.unfold_holds, ArtinGalois.LabelFubiniReduction.fubiniLabelOfCoverTranslation_holds,
    ArtinGalois.CyclePoincareDualitySplit.finDimQ_holds, ArtinGalois.CyclePoincareDualitySplit.nondeg_holds, ArtinGalois.CyclePoincareDualitySplit.pDCycJ_holds, ArtinGalois.CyclePoincareDualitySplit.pairInt_holds,
    ArtinGalois.CyclePoincareDualitySplit.pairStokes_holds, ArtinGalois.PoincareDualCycles.finDimH_holds, ArtinGalois.PoincareDualCycles.poincareDualOfCycleDuality_holds, ArtinGalois.FundamentalChainPullback.pullFund_holds,
    ArtinGalois.FundamentalChainRealization.boundarySimplexLabelsNotSpanning_holds, ArtinGalois.FundamentalChainRealization.neatLevelConjugateImplication_holds, ArtinGalois.FundamentalChainRealization.fundRealJ_holds, ArtinGalois.FundamentalChainRealization.shortestVectorLabellingExists_holds,
    ArtinGalois.FundamentalChainRealization.phiSwap_holds, ArtinGalois.FundamentalChainRealization.smallFundJ_holds, ArtinGalois.FundamentalChainRealization.topCard_holds, ArtinGalois.SmallTriangulationOrientation.orientInv_holds,
    ArtinGalois.TwistedCoverLabel.translationLabelImplication_holds, ArtinGalois.SmallRelativeCycleSubdivision.relativeChainAssembly_holds, ArtinGalois.ZA.firstCyclePairing_holds, ArtinGalois.ZA.secondCyclePairing_holds,
    ArtinGalois.ZA.p4C_holds, ArtinGalois.ZA.cocycleFormHypotheses_holds, ArtinGaloisProofs.LabelHadamardSplit.split_join, ArtinGaloisProofs.CoordinateChangeLabels.labelCoveringCompat_of,
    ArtinGaloisProofs.RelativeDegree.geo_of_polyhedralFan, ArtinGaloisProofs.StokesLabels.stokes_of, ArtinSoluble.X.Fr.exists_isL]
theorem _root_.ArtinSoluble.L.Op.fundEigen : type_of% (@_root_.ArtinSoluble.L.Op.fundEigen_type _) := @_root_.ArtinSoluble.L.Op.fundEigen_proof

end ArtinSoluble
