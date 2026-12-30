import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.Trace
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FrattiniTrivialAction


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace

section
variable {p : ℕ} [Fact p.Prime] {X : FrAtEveryPrime p} {N : Subgroup X.Q} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} {ρ' : X.E →* Matrix κ κ ℚ_[p]} {φ' : κ → X.Q → ℚ_[p]} {x : κ → X.Q}

theorem vecMul_of_transformsBy_atEveryPrime (h : TransformsByAtEveryPrime ρ φ) (e q) : (φ · q) ᵥ* ρ e = (φ · (X.κ e⁻¹ q)) := funext fun i => by
  rw [(h.2 i).2]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end

end ProPGrothendieck.SurfaceGroupOuterActions.C
