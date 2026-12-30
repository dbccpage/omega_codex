import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.Part04

namespace ProPGrothendieck.NodalCurveReduction
open ProPGrothendieck.SeriesGrowthTranscendence
theorem nodalCurveLimits_of_residueCurvesAndSheets : FunctionAndNormValues₂ → DualisingSheafSections → LimitsOfRows → FiniteElementsStatement → UltraproductCurveStatement → ReductionSecondAuxiliaryStatement → ChangeOfScale → PeriodStatement → ResidueCurvesAndSheets → NodalCurveLimits := fun n g l u t o s p k =>
  nodalCurveLimits_of_genericity (gea_of_nrm_gen_overValuationSubring_per n g o p) (geb_of_overValuationSubring_changeOfScale n g l o s) (gec_of_lim_overValuationSubring_changeOfScale l o s) (ged_of_nrm_gen_overValuationSubring n g o) l u t k
end ProPGrothendieck.NodalCurveReduction
