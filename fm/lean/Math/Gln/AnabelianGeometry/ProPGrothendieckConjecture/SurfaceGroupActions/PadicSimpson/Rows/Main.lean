import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.Analyticity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.FibreSums
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.BoundedTraces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.Relation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.Jets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.DualNumbers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.CocycleTraces.CornerEntry
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.CurveGroupMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.KummerRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.Generators

namespace ProPGrothendieck.PadicSimpsonCocycles
theorem lp_RWq : W0 → PowerSeriesValueBounds → CocyclesWithGivenValues → LayerRepresentations → CornerRules → RestrictionSmallCharts → FieldNaturality → GG → CornerAnalyticAlongLine → GermFamilyStatement → GermFamilyExists → ReductionRowsStatement := fun w mp kz sb cr re hf gg an rg ra =>
  rw_of w mp (homomorphismsWithGivenValues_of_cocycles w kz) (seriesCocycleProperties_of_cocyclesWithGivenValues w kz) (lp_KF w mp kz) sb cr re hf gg rg ra (towerLevels_of_seriesCocycleProperties w mp (homomorphismsWithGivenValues_of_cocycles w kz) (seriesCocycleProperties_of_cocyclesWithGivenValues w kz) sb hf cr an)
theorem lp_RW : W0 → CocyclesWithGivenValues → RestrictionSmallCharts → FieldNaturality → GG → CornerAnalyticAlongLine → ReductionRowsStatement := fun w kz re hf gg an =>
  have sb := curve_group_map_of_inertiaGeneration w (kummerCocyclesFixedFields_of_hypothesis w) (lp_cg w)
  lp_RWq w (lp_MP w) kz sb (corner_entry_of_base_of_fieldNaturality w hf) re hf gg an (row_fibre_sums_of_base w (lp_MP w)) (row_analyticity_of_base w (lp_MP w) kz (lp_KF w (lp_MP w) kz) sb (corner_entry_of_base_of_fieldNaturality w hf) an)
end ProPGrothendieck.PadicSimpsonCocycles
