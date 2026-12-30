import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.EndGaussField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.EndEstimateReduction

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
theorem end_estimate_of_base : W0 → H1 → DL := fun w h => end_estimate_of_reduced_end_estimate w h (dls_of_w0 w)
end ProPGrothendieck.PadicSimpsonCocycles
