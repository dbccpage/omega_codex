import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Weights.Homomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.WeightSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

namespace ProPGrothendieck.SurfaceGroupOuterActions.K
theorem onePunctureWeights_of_HA_PT_WW : LayerCohomologyBasis → SectionOperators → WW → WeightsFromThreeFrames := fun ha pt ww => weightsFromThreeFrames_of_weightsFromOperators ha pt ww (ZW1_of_DC_HA unipotent_dc_holds ha)
end ProPGrothendieck.SurfaceGroupOuterActions.K
