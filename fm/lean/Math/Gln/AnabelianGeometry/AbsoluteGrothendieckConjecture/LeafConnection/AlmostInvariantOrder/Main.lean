import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AlmostInvariantOrder.Projection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GridBound.Main

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem almostInvariantLowLevelBound_of_norm_properties (hT : ConstantIndependentOfOpenSubgroup p) (hI : IsNormProperties p) (_hD : IndependenceStatement p) (hP : FractionFieldNormCompletion) : AlmostInvariantLowLevelBound p :=
  AbsoluteGrothendieck.LeafAlmostInvariantDescent.R2.r2_last (projection_of_isNormProperties hI hP) hT

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AlmostInvariantOrder
