import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Tower


noncomputable section

namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

def IsProPSurfaceGroupAtEveryPrime : Prop := 2 ≤ p ∧ ProP p Q ∧ SurfSys p ⊤ g a b

end ProPGrothendieck
