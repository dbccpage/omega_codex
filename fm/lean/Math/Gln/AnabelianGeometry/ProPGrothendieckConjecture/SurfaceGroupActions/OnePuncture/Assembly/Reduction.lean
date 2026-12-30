import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Implications
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Commutant.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Weights.Commutation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Cocycles.LocallyPolynomialDerivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Cocycles.ClosedSurfaceFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Cocycles.ExtensionByZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Cocycles.TwoCuspCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Weights.FreePresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Weights.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Weights.Lifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.FundamentalGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.CurveReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.SubFrame
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyAssembly

namespace ProPGrothendieck.SurfaceGroupOuterActions.K
theorem onePuncture_FL1_of_HA_PT_WW_ND_CV_FL_GR_FM : LayerCohomologyBasis → SectionOperators → WW → EdgeSurvivesCapping → LocalCurveComparison → SurfaceActionLimitTower.OpenImageCriterion → CurveFamilyReduction.FamilyHasCurveFibres → SurfaceActionLimitTower.HyperbolicOneFibreCriterion → SurfaceActionLimitTower.OnePunctureOpenImageCriterion := fun ha pt ww nd cv fl gr =>
  onePuncture_FL1_of_curveReduction genusZero_FA_holds onePunctureCurves_CP_holds (weightLifting_of_CP_WT onePunctureCurves_CP_holds (onePunctureWeights_of_HA_PT_WW ha pt ww)) (onePunctureCurves_NC_of_CP_NB_FL_GR onePunctureCurves_CP_holds (onePunctureCurves_NB_of_FA genusZero_FA_holds) fl gr) puncturedFundamentalGroup_TC_holds (onePunctureCurves_LN_of_LQ_TC_ND_CV onePunctureCurves_LQ_holds puncturedFundamentalGroup_TC_holds nd cv)
theorem onePuncture_OfV1_holds : LeadingTermImplications := by
  obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, m⟩ := onePuncture_implications_conjunction
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, onePunctureCommutant_RC_of_AN_K0, weightCommutation_of_AN_LI_DC_OP, locallyPolynomialDerivation_of_AN_OP_CM_ZS, closedSurfaceFunctions_of_AN_OP_HA_SF, extensionByZero_of_closedSurfaceFunctions, twoCuspCharacters_of_extensionByZero, freePresentationWeights_of_extendedJets, onePuncture_FL1_of_HA_PT_WW_ND_CV_FL_GR_FM⟩
theorem onePuncture_loopLeadingTerm_holds : LeadingTermCalculusVariant := loopLeadingTerm_of_AN_LI_K0_RP_FM unipotent_an_holds unipotent_li_holds unipotent_k0_holds unipotent_rp_holds (onePunctureLie_FM_of_AN_RP unipotent_an_holds unipotent_rp_holds)
theorem onePuncture_weightFiltration_holds : N1 := weightFiltration_of_GC_FM_SK1_LI1 unipotent_gc_holds (onePunctureLie_FM_of_AN_RP unipotent_an_holds unipotent_rp_holds) onePuncture_loopLeadingTerm_holds (onePuncture_implications_conjunction.2.2.1 unipotent_an_holds unipotent_li_holds unipotent_k0_holds unipotent_gb_holds unipotent_gc_holds onePuncture_loopLeadingTerm_holds)
theorem one_puncture_of_inducedFamily_of_scalarCommutant (gw : MarkedInducedFamilyExists) (cs : ScalarCommutantLevelExists) : SurfaceActionLimitTower.OnePunctureOpenImageCriterion := by
  obtain ⟨-, -, -, -, c5, ld, gd, kf, ni, lf, gv, g0, go, -, zs, iz, i0, i1, iw, ww, fl⟩ := onePuncture_OfV1_holds
  have ld := ld unipotent_an_holds unipotent_rp_holds onePuncture_loopLeadingTerm_holds
  have gd := gd unipotent_rp_holds onePunctureFamily_C4 (c5 onePuncture_loopLeadingTerm_holds onePuncture_weightFiltration_holds) ld.1 ld.2
  have i0 := i0 unipotent_an_holds unipotent_op_holds unipotent_ha_holds unipotent_sf_holds
  exact fl unipotent_ha_holds genusZero_PT_holds (ww unipotent_op_holds unipotent_jd_holds (ni unipotent_rp_holds unipotent_op_holds (kf unipotent_an_holds unipotent_rp_holds unipotent_k0_holds unipotent_op_holds unipotent_kb_holds unipotent_kx_holds) gd unipotent_yf_holds unipotent_mi_holds) unipotent_mb_holds
    (go unipotent_rp_holds gd (GK_of_AN_LI_RP_K0_DC unipotent_an_holds unipotent_li_holds unipotent_rp_holds unipotent_k0_holds unipotent_dc_holds) (lf unipotent_rp_holds).1 (gv gw) (g0 unipotent_an_holds)) unipotent_uu_holds
    (iw unipotent_an_holds unipotent_op_holds unipotent_ha_holds unipotent_av_holds cs i0 (i1 unipotent_an_holds unipotent_op_holds unipotent_ha_holds unipotent_sf_holds (lf unipotent_rp_holds).2 (iz unipotent_an_holds unipotent_op_holds unipotent_cm_holds (zs unipotent_an_holds unipotent_li_holds unipotent_dc_holds unipotent_op_holds)) i0)) unipotentFunctionsStatement_holds unipotent_jj_holds)
    onePunctureCurves_ND_holds genusZero_CV_holds open_image_criteria_and_frattiniTrivialActionExists.1.2 CurveFamilyReduction.gr_holds₂ TowerLevels₃.fm_holds₃
end ProPGrothendieck.SurfaceGroupOuterActions.K
