import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.MainChowForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Comparison.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.LinearConstancy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Stability
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.Main

namespace ProPGrothendieck.NodalCurveReduction
theorem ofS_holds : OfS := ⟨fun _ => ine, fun _ _ => nodalLayerExists_holds, fun _ _ => nodalLayerPointsFunctions_holds, fun _ _ _ => ⟨nodalLayerDegrees_holds, nodalLayerSheets_holds⟩, fun _ _ _ g _ => nodalLayerForms_of_dualisingSheafSections g, dc5_of_dc1_dc2_dc3_dc4, nodalLayerChowForm_of_layerForms, dc7_of_dc1_dc2_dc6, rad_of_nrm_gen, chx_of_gen_deep_chx_rad_dc0_dc2_dc6, lcs_of_nodalCurveLimits_chowFormLinearFactors⟩
theorem chowFormExists_and_linearConstancy (gen : DualisingSheafSections) (all : ReductionCombinedStatement) (unq : FormUniquenessStatement) (pen : PencilStatement) (sum : GraphSumStatement) (chx : ChowFormExists₂) (deep : DeepLayerStatement) (sca : ChangeOfScale) (per : PeriodStatement) (chu : ChowFormUnique) (ges : NodalCurveLimits) (lch : ChowFormLinearFactors)
    (ht : PadicSimpsonCocycles.CornerIsLinearForm) (ub : PadicSimpsonCocycles.CornerUniformBound) (fb : PadicSimpsonCocycles.CocycleSpanRankAndBound) (r1 : PadicSimpsonCocycles.R1) (r2 : PadicSimpsonCocycles.R2) : SurfaceActionLimitTower.J.LayerChowDataExists ∧ SurfaceActionLimitTower.J.ChowFormLimitsAgree :=
  have c := nodalLayerChowForm_and_chowFormExists gen all unq pen sum chx deep
  ⟨c.2, lcs_of_nodalCurveLimits_chowFormLinearFactors (SurfaceActionLimitTower.A.st_holds SeriesGrowthTranscendence.standardPartFieldExists_holds) SeriesGrowthTranscendence.t_head.2.2.2.2.2.1 SeriesGrowthTranscendence.t_head.2.2.2.2.2.2.2.1 ges lch nodalLayerExists_holds nodalLayerDegrees_holds (dc5_of_dc1_dc2_dc3_dc4 SenTheoryCharts.ev_holds₂ functionAndNormValues ht ub fb r1 r2 sca nodalLayerPointsFunctions_holds nodalLayerDegrees_holds (nodalLayerForms_of_dualisingSheafSections gen) nodalLayerSheets_holds) (dc7_of_dc1_dc2_dc6 functionAndNormValues gen per chu deep nodalLayerPointsFunctions_holds nodalLayerDegrees_holds c.1)⟩
end ProPGrothendieck.NodalCurveReduction
