import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.PlaneStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.PlaneLattice

namespace AbsoluteGrothendieck.ClosedSurfaceClasses
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology Matrix
open AbsoluteGrothendieck.L0 (Eqv)
open AbsoluteGrothendieck.T0 (PS Gen WeightedEulerOperator)
open AbsoluteGrothendieck.LeafAlmostInvariantDescent (CharacterSumFunctions IsMultiplicativeSpectralNorm GenericAtAllScales pr)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def PlaneSplittingImplicationAtEveryPrime : Prop := Dat_Cut_atEveryPrime p → Gen_Cut_atEveryPrime p → L1_Cut_atEveryPrime p → S_Cut_atEveryPrime p → RowsToColumnsTransfer p → HolomorphicEigenvectorExpansion p → GaussLineGradedMatrixExistsAtEveryPrime p → Bd_Cut p →
  Up.ConstantClassPlane.PlaneSplittingModCuspVectorAtEveryPrime p

end

end AbsoluteGrothendieck.ClosedSurfaceClasses
