import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Defs

namespace AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def W_Cut : Prop :=
  ∀ (ν : Dist p ℤ_[p]) (R : ℝ) (e : ℚ_[p] → ℂ_[p]), Rat p ν → BddInd p ν R → IsAddCharWithIntegerKernel p e →
    (∀ ε > 0, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ f : LocallyConstant ℤ_[p] ℂ_[p],
      (∀ y : ℤ_[p], f y = e ((y : ℚ_[p]) / (p : ℚ_[p]) ^ M)) → ‖ν f‖ ≤ ε) → ν = 0

end
end AbsoluteGrothendieck.SecondMomentDistributions
