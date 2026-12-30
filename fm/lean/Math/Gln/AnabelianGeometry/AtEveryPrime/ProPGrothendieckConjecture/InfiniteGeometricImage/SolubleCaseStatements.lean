import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.SO
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroupAtEveryPrime)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)

def ForallSurfaceGroupsAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime], ClosedProPSurfaceGroupAtEveryPrime p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] Y, T p Y

end ProPGrothendieck.SO
