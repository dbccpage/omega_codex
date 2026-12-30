import Gln.GaussianModel.Cohomology.CommutingProjectors.MomentDistance
namespace GaussianCohomology.Spin
open GaussianFoundations.Laurent

structure Overlap (R : Type) [OpField R] (κ b : ℝ) where
  g : Frame → Frame → Label R ℝ
  smul (γ : Sym) {a a'} : a ⫫ a' → γ • g a a' = g (γ • a) (γ • a')
  small {a a'} : a ⫫ a' → Small (g a a')
  symm {a a'} : a ⫫ a' → g a a' = g a' a
  commute {a a' a''} : a ⫫ a' → a ⫫ a'' → a' ⫫ a'' → (g a a').Commute (g a a'')
  cycle {n} {a : Fin (n + 2) → Frame} : Pairwise (a · ⫫ a ·) → moment 1 (.ofFn fun i => g (a i) (a (i + 1))) = κ ^ (n + 2) * b

end GaussianCohomology.Spin
