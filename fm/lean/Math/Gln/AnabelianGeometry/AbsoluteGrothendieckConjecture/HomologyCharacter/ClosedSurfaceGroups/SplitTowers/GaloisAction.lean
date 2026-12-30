import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.GaloisAction

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Arith
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F H0 α β ρ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}

structure Arith (X : Base p) where
  G1 : Subgroup (padicAbsGaloisGroup p)
  G1_open : IsOpen (G1 : Set (padicAbsGaloisGroup p))
  ρ1 : G1 →* MulAut X.F
  cont : Continuous fun q : G1 × X.F => ρ1 q.1 q.2
  mem : ∀ τ : padicInertiaSubgroup p, τ ∈ X.H0 ↔ (τ : padicAbsGaloisGroup p) ∈ G1
  res : ∀ (τ : X.H0) (σ : G1), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) → ρ1 σ = X.ρ τ
  ht : AbsoluteGrothendieck.L0.HasHodgeTateHomology ρ1

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
