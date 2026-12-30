import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.CocycleBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Leaves
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LimitsOfSolutions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.EchelonForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.TriangularForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra

namespace ProPGrothendieck.SO.P
open ProPGrothendieck.VirtuallySolubleAction (nodalCurveReduction_holds₇)
theorem fc_holds₂ : TwoLeafPointsFirstGood := twoLeafPointsFirstGood_of_goodBasisAtPoint goodBasisAtPoint_holds sk_holds (st_of saturatedStableFree_holds)
theorem ba_holds₂ : GradedBasesMoments := gradedBasesMoments_of_nodalCurveReduction nodalCurveReduction_holds₇ (ev_of nodalCurveReduction_holds₇) existsEigenbasis_holds sk_holds (st_of saturatedStableFree_holds)
theorem kw_holds₂ : FlagInBasis := flagInBasis_of_nodalCurveReduction nodalCurveReduction_holds₇ (ev_of nodalCurveReduction_holds₇)
theorem ju_of_l2 (l2 : L2) : NoPlaneInnerError := noPlaneInnerError_of_jumpAlongLeaf (jumpAlongLeaf_of_twoLeafPointsFirstGood fc_holds₂ ba_holds₂ kw_holds₂ l2) (auxiliary_reduction_of nodalCurveReduction_holds₇) (in_of nodalCurveReduction_holds₇ (ev_of nodalCurveReduction_holds₇))
theorem s1_of_l2_cg_fm_pl (l2 : L2) (cg : CompactAutomorphismGroups) (fm : LogarithmsOnLayer) (pl : PlanesFromVectors) : C.S1 := s1_of nodalCurveReduction_holds₇ cg (ju_of_l2 l2) logarithmWeights_ph_holds fm pl commutingPairsBilinearForm_holds
theorem bw_of_l2_gp_cg_fm_pl_nu_wl_r3_hh (l2 : L2) (gp : ExistsComplementedPoint) (cg : CompactAutomorphismGroups) (fm : LogarithmsOnLayer) (pl : PlanesFromVectors) (nu : UnipotentLogsNilpotent) (wl : SingleWeightLifts) (r3 : R3) (hh : ConstantMomentsOrInnerKernel) : UnipotentSubgroupWeights :=
  unipotentSubgroupWeights_of_bilinearFormBlocks cg logarithmWeights_ph_holds (ju_of_l2 l2) fm pl (noPlaneConstantMoments_of_jumpAlongLeaf (jumpAlongLeaf_of_twoLeafPointsFirstGood fc_holds₂ ba_holds₂ kw_holds₂ l2) kw_holds₂ gp) r3 wl hh bilinearFormBlocks_holds nu
end ProPGrothendieck.SO.P
