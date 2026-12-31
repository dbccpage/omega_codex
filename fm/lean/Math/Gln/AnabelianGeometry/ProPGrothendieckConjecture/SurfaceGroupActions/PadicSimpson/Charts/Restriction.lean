import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.SeparatingElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.RestrictionFromSheets

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem lp_re : W0 → RestrictionSmallCharts := fun w => lp_re' w (re_sh w)
end ProPGrothendieck.PadicSimpsonCocycles
