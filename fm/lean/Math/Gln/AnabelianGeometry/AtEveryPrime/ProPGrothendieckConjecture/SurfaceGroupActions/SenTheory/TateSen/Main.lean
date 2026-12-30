import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Main
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Cocycles
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.DecompletedCocycle


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

theorem tm_of_ex_ds_dc_atEveryPrime : PadicExponentialAtEveryPrime → CocycleDescent₂ → Decompletion₂ → TMAtEveryPrime := fun ex ds dc => tateSenCocycle_a_atEveryPrime ds dc (decompleted_cocycle_of_padicExponential_atEveryPrime ex dc)

end ProPGrothendieck.SenTheoryCharts
