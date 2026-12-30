import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.FiberProduct

namespace ProPGrothendieck.IR
theorem levelConclusion_full : IK ∧ HyperbolicCurveExample := ⟨levelConclusion_head, hyperbolicCurveExample_of_IK levelConclusion_head⟩
end ProPGrothendieck.IR
