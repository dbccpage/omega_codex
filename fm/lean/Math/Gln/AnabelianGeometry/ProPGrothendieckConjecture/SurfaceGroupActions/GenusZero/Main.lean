import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Assembly.Part02

namespace ProPGrothendieck.SurfaceGroupOuterActions.K
theorem genusZero_OfZ1_holds : BracketSymbolImplications := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j⟩ := genusZero_reductions
  exact ⟨a, b, c, d, e, f, g, h, i, j, CL_of_HA, RZ_of_OP_DC_HA_AV_CL, WZ_of_RP_OP_JD_HA_UU_TZ_NZ_TT_OZ_RZ, framesAndWeightsAtPoint_of_sectionOperators, genusZero_FL0⟩
theorem genusZero_FL0_and_ML0 : SurfaceActionLimitTower.GenusZeroDenseImageCriterion ∧ SurfaceActionLimitTower.PuncturedLineExamples := ⟨FL0_of_TZ_NZ_TT_OZ genusZero_TZ_holds genusZero_NZ_holds genusZero_TT_holds genusZero_OZ_holds, genusZero_ML0_holds⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
