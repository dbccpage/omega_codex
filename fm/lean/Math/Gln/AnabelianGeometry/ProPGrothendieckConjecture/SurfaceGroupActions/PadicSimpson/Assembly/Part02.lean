import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.Invariance
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.AnalyticInvariants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.CoefficientsWithoutPoles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.Residue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.KummerRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.Generators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.CurveGroupMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.LimitAutomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.CornerEntry
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.DualNumbers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.AffineMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.Presentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.BilinearPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.DimensionCount
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.ComponentCosets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.VertexCoboundary
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.VertexFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.Transport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.FamilySpreading
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.UnitCriterion.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.RegularPart.ExponentialCancellation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.RegularPart.OneSheet
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.RegularPart.OneComponent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.TreeCochains
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.GraphOfGroups

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
theorem th_of_w0_re_he_hu_hf (w : W0) (re : RestrictionSmallCharts) (he : FieldOnChart₂) (hu : FirstAuxiliaryReduction) (hf : FieldNaturality) : FieldOnChart := lp_th w (kummerCocyclesFixedFields_of_hypothesis w) (circle_charts_with_derivation_of_base w) re he hu (corner_entry_of_base_of_fieldNaturality w hf)
theorem sb_of_w0 (w : W0) : LayerRepresentations := curve_group_map_of_inertiaGeneration w (kummerCocyclesFixedFields_of_hypothesis w) (lp_cg w)
theorem iy_of_w0 (w : W0) : InertiaAtMarkedPoints := inertiaAtMarkedPoints_of_inertiaGeneration w (kummerCocyclesFixedFields_of_hypothesis w) (lp_cg w) (sb_of_w0 w)
theorem homomorphism_statement_of_fixed_ring_density : W0 → ChartReductionStatement → RestrictionSmallCharts → FieldOnChart₂ → FirstAuxiliaryReduction → FieldNaturality → FX → CornerIsLogarithmicForm := fun w cn re he hu hf fx =>
  lp_hv' w (th_of_w0_re_he_hu_hf w re he hu hf) cn hf (corner_entry_of_base_of_fieldNaturality w hf) (simple_pole_form_decomposition_of_base w (normOffFiniteFibres_of_hypothesis w) (boundaryPlacesOnCharts_of_hypothesis w) (kummerCocyclesFixedFields_of_hypothesis w) (lp_cg w) (simplePoleFormAlgebraic_of_normOffFiniteFibres w (normOffFiniteFibres_of_hypothesis w) (kummerCocyclesFixedFields_of_hypothesis w) fx))
theorem reciprocity_of_fieldNaturality : W0 → ChartReductionStatement → RestrictionSmallCharts → FieldOnChart₂ → FirstAuxiliaryReduction → FieldNaturality → FX → SumOfResidues₃ → ReciprocityStatement := fun w cn re he hu hf fx rz =>
  lp_hz' w (th_of_w0_re_he_hu_hf w re he hu hf) (normOffFiniteFibres_of_hypothesis w) (boundaryPlacesOnCharts_of_hypothesis w) (kummerCocyclesFixedFields_of_hypothesis w) (lp_cg w) cn (corner_entry_of_base_of_fieldNaturality w hf) fx rz
theorem homomorphism_dimension_count_of_base : W0 → FieldNaturality → CornerIsLogarithmicForm → ReciprocityStatement → FV := fun w hf hv hz => lp_fv' w (kummerCocyclesFixedFields_of_hypothesis w) (lp_cg w) (corner_entry_of_base_of_fieldNaturality w hf) hv hz (inertia_presentation_of_base w SurfaceActionWeightCriterion.curveGroupComparison_holds) (logarithmicFormsExist_of_hypotheses w SurfaceActionWeightCriterion.curveGroupComparison_holds) isotropicSubspace_holds
theorem lp_mv : W0 → CocyclesWithGivenValues → SecondAuxiliaryReduction := fun w _ =>
  lp_mv' w (SurfaceActionWeightCriterion.layerMayerVietoris_of_boundedCochainGluing SurfaceActionWeightCriterion.curveGroupComparison_holds SurfaceActionWeightCriterion.boundedCochainGluing_holds) (iy_of_w0 w) lp_HM' (sb_of_w0 w) (layerGenusFormula_of_inertiaAtMarkedPoints w SurfaceActionWeightCriterion.curveGroupComparison_holds (sb_of_w0 w) (iy_of_w0 w)) (graphClassSubspace_of_inertiaAtMarkedPoints w SurfaceActionWeightCriterion.boundedCochainGluing_holds (iy_of_w0 w) lp_HM')
theorem lp_ht : W0 → CocyclesWithGivenValues → FieldNaturality → CornerIsLogarithmicForm → CornerIsLinearForm := fun w _ hf => lp_ht' w (kummerCocyclesFixedFields_of_hypothesis w) (lp_cg w) (iy_of_w0 w) lp_HM' (sb_of_w0 w) (corner_entry_of_base_of_fieldNaturality w hf) hf
theorem cocycleSpanRankAndBound_of_fieldNaturality : W0 → CornerIsLinearForm → FieldNaturality → CornerIsLogarithmicForm → FV → SecondAuxiliaryReduction → CocycleSpanRankAndBound := fun w ht hf => lp_fb' w (kummerCocyclesFixedFields_of_hypothesis w) (lp_cg w) (iy_of_w0 w) lp_HM' (sb_of_w0 w) (corner_entry_of_base_of_fieldNaturality w hf) ht hf
theorem smallJetsAtZeros_of_division : W0 → ChartReductionStatement → RestrictionSmallCharts → FieldOnChart₂ → FirstAuxiliaryReduction → FieldNaturality → FX → LevelZeroOnSheet → DivisionStatement → CornerIsLinearForm → SmallJetsAtZeros := fun w cn re he hu hf fx sg dv _ =>
  lp_bn' w (iy_of_w0 w) lp_HM' cocyclesWithGivenValues_holds (sb_of_w0 w) hf (corner_entry_of_base_of_fieldNaturality w hf) (homomorphism_statement_of_fixed_ring_density w cn re he hu hf fx) (lp_b3 w (boundaryPlacesOnCharts_of_hypothesis w) (normOffFiniteFibres_of_hypothesis w) (kummerCocyclesFixedFields_of_hypothesis w) (lp_cg w) cn re sg
    (lp_b1 w (th_of_w0_re_he_hu_hf w re he hu hf) (normOffFiniteFibres_of_hypothesis w) re he hu (corner_entry_of_base_of_fieldNaturality w hf) fx sg) (lp_b2 w (th_of_w0_re_he_hu_hf w re he hu hf) (normOffFiniteFibres_of_hypothesis w) re (corner_entry_of_base_of_fieldNaturality w hf) dv (kummerCocyclesFixedFields_of_hypothesis w) (lp_cg w)))
end ProPGrothendieck.PadicSimpsonCocycles
