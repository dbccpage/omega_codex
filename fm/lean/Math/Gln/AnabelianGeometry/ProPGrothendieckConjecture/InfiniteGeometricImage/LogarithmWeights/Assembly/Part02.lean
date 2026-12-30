import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.TorsionPointsDense

namespace ProPGrothendieck.SO.P
open ProPGrothendieck.VirtuallySolubleAction (nodalCurveReduction_holds₇)
theorem logarithmWeight_holds : NoPlaneInnerError := ju_of_l2 (l2_of nodalCurveReduction_holds₇)
theorem s1_and_bw_of_cg_fm_pl_nu_wl (h : CompactAutomorphismGroups ∧ LogarithmsOnLayer ∧ PlanesFromVectors ∧ UnipotentLogsNilpotent ∧ SingleWeightLifts) : C.S1 ∧ (R3 → ConstantMomentsOrInnerKernel → UnipotentSubgroupWeights) := ⟨s1_of_l2_cg_fm_pl (l2_of nodalCurveReduction_holds₇) h.1 h.2.1 h.2.2.1, bw_of_l2_gp_cg_fm_pl_nu_wl_r3_hh (l2_of nodalCurveReduction_holds₇) (existsComplementedPoint_of_gradedBasesMoments nodalCurveReduction_holds₇ ba_holds₂) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
end ProPGrothendieck.SO.P
