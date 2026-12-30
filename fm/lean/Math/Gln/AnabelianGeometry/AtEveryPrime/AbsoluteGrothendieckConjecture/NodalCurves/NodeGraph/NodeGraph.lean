import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.NodeGraph
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.Main

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem pre_main_atEveryPrime : GraphOfNodeFamilyExistsAtEveryPrime p := pre_of_atEveryPrime p (pre_delta p) (pre_asm p)

end

end AbsoluteGrothendieck.MarkedGraphOfGroups
