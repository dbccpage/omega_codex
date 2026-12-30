import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint


noncomputable section

namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointDataAtEveryPrime)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp Dbl)

def IdentityIsBasePointDataAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime], 2 ≤ p → isBasePointDataAtEveryPrime (.id (padicAbsGaloisGroup p)) ⊤ (· = 1)

end ProPGrothendieck.MarkedSurfaceGroups
