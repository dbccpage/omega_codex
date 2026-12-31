import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Statement

namespace AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

def natPowersApproximateAtEveryPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 ≤ p → ∀ a b : ℤ_[p], ‖a - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹ → ‖b - 1‖ ≤ ‖a - 1‖ →
    ∀ L : ℕ, ∃ x : ℕ, ‖b - a ^ x‖ ≤ ‖a - 1‖ * ((p : ℝ) ^ L)⁻¹

end

end AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients
