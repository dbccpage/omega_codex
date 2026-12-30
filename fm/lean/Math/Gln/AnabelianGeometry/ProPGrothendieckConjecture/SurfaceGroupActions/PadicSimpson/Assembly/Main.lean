import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.AffineMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.ChartSolutions.Uniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.ChartSolutions.Functoriality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.IdealGenerator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.RankOne
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Analyticity.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.LayerGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.InertiaFieldParameter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.FixedZeros
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.Main

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem lp_of : ChartReductionImplications := fun w => ⟨proTwoSectionsEllipticCurve_of_base w, lp_re w, chart_solution_existence_of_base w, lp_h1 w, weighted_gluing_of_base w, fun h => ⟨fixed_ring_rational_density_of_base w h, end_estimate_of_base w h, sheet_statement_of_base w h, divisionStatement_of_hypotheses w h⟩, zeroOrder_of_hypotheses w, fun a b c => ⟨firstAuxiliaryReduction_of_hypotheses w a b c, lp_HF w a b c⟩,
  lp_GE w, rank_one_trace_of_base w, analyticity_of_fieldNaturality w, fun a b c d e f => ⟨homomorphism_statement_of_fixed_ring_density w a b c d e f, reciprocity_of_fieldNaturality w a b c d e f⟩, homomorphism_dimension_count_of_base w, lp_mv w, lp_ht w, corner_uniform_bound_of_base w, cocycleSpanRankAndBound_of_fieldNaturality w, lp_RW w, smallJetsAtZeros_of_division w,
  fun a b c d e f => ⟨lp_R2 w a b c d e f, lp_R1 w a b c d e f⟩⟩
theorem kz_holds₂ : CocyclesWithGivenValues := cocyclesWithGivenValues_of_hypothesis padicSimpson_w0
theorem hu_holds : FirstAuxiliaryReduction := firstAuxiliaryReduction_of_hypotheses padicSimpson_w0 padicSimpson_areEdgeRepresentatives dl_holds₂ he_holds₂
theorem fieldNaturality_holds : FieldNaturality := lp_HF padicSimpson_w0 padicSimpson_areEdgeRepresentatives dl_holds₂ he_holds₂
theorem circleLineUnitGenerator_holds : PadicSimpsonCocycles.CircleLineUnitGenerator := lp_GE padicSimpson_w0 fx_holds₃ sg_holds₂
theorem gg_holds₂ : GG := rank_one_trace_of_base padicSimpson_w0 padicSimpson_areEdgeRepresentatives he_holds₂ hu_holds fieldNaturality_holds sg_holds₂ circleLineUnitGenerator_holds
theorem an_holds₃ : CornerAnalyticAlongLine := analyticity_of_fieldNaturality padicSimpson_w0 padicSimpson_areEdgeRepresentatives hu_holds fieldNaturality_holds sg_holds₂
theorem hv_holds₂ : CornerIsLogarithmicForm := homomorphism_statement_of_fixed_ring_density padicSimpson_w0 cn_holds₂ padicSimpson_areEdgeRepresentatives he_holds₂ hu_holds fieldNaturality_holds fx_holds₃
theorem hz_holds₃ : ReciprocityStatement := reciprocity_of_fieldNaturality padicSimpson_w0 cn_holds₂ padicSimpson_areEdgeRepresentatives he_holds₂ hu_holds fieldNaturality_holds fx_holds₃ rz_holds₂
theorem fv_holds : FV := homomorphism_dimension_count_of_base padicSimpson_w0 fieldNaturality_holds hv_holds₂ hz_holds₃
theorem secondAuxiliaryReduction_holds : SecondAuxiliaryReduction := lp_mv padicSimpson_w0 kz_holds₂
theorem padicSimpson_ht : CornerIsLinearForm := lp_ht padicSimpson_w0 kz_holds₂ fieldNaturality_holds hv_holds₂
theorem ub_holds : CornerUniformBound := corner_uniform_bound_of_base padicSimpson_w0 kz_holds₂ fieldNaturality_holds gg_holds₂
theorem fb_holds₃ : CocycleSpanRankAndBound := cocycleSpanRankAndBound_of_fieldNaturality padicSimpson_w0 padicSimpson_ht fieldNaturality_holds hv_holds₂ fv_holds secondAuxiliaryReduction_holds
theorem padicSimpson_rw : ReductionRowsStatement := lp_RW padicSimpson_w0 kz_holds₂ padicSimpson_areEdgeRepresentatives fieldNaturality_holds gg_holds₂ an_holds₃
theorem bn_holds₂ : SmallJetsAtZeros := smallJetsAtZeros_of_division padicSimpson_w0 cn_holds₂ padicSimpson_areEdgeRepresentatives he_holds₂ hu_holds fieldNaturality_holds fx_holds₃ sg_holds₂ dv_holds padicSimpson_ht
theorem padicSimpson_r2 : R2 := lp_R2 padicSimpson_w0 kz_holds₂ fieldNaturality_holds padicSimpson_ht gg_holds₂ ze_holds₂ padicSimpson_rw
theorem padicSimpson_r1 : R1 := lp_R1 padicSimpson_w0 kz_holds₂ fieldNaturality_holds padicSimpson_ht gg_holds₂ ze_holds₂ padicSimpson_rw bn_holds₂
theorem p_head : CornerIsLinearForm ∧ CornerUniformBound ∧ CocycleSpanRankAndBound ∧ R1 ∧ R2 := ⟨padicSimpson_ht, ub_holds, fb_holds₃, padicSimpson_r1, padicSimpson_r2⟩
end ProPGrothendieck.PadicSimpsonCocycles
