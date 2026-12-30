import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.DecompletedCocycle

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
theorem tm_of_ex_ds_dc : PadicExponential → CocycleDescent₂ → Decompletion₂ → TM := fun ex ds dc => tateSenCocycle_a ds dc (decompleted_cocycle_of_padicExponential ex dc)
end ProPGrothendieck.SenTheoryCharts
