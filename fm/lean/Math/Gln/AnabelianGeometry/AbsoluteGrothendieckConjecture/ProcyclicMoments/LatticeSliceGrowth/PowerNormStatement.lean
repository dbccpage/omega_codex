import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.Statements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def NormOneAddPowPowSubOne : Prop :=
  ∀ k d : ℕ, 2 ≤ k → ‖(1 + (p : ℤ_[p]) ^ k) ^ d - 1‖ = ‖(d : ℤ_[p])‖ * (p : ℝ) ^ (-(k : ℤ))

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
