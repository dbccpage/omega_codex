import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.WeightEigenfunctions
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
open scoped Topology
variable {p : ℕ} [Fact p.Prime] {X : FrAtEveryPrime p}

theorem action_inv_apply_action₃_atEveryPrime (e : X.E) (q : X.Q) : X.κ e⁻¹ (X.κ e q) = q := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

end ProPGrothendieck.SurfaceGroupOuterActions.C
