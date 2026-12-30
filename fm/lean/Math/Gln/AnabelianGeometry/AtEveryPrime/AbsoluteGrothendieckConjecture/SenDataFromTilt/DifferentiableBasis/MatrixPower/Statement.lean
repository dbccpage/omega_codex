import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def padicIntPowLogPropsAtEveryPrime : Prop :=
  2 ≤ p → ∀ (u : ℤ_[p]) (L : ℕ), 2 ≤ L → ‖u - 1‖ = (p : ℝ) ^ (-(L : ℤ)) →
    (∀ n : ℕ, padicIntBinomialPow p u (n : ℤ_[p]) = u ^ n) ∧
    (∀ a b : ℤ_[p], padicIntBinomialPow p u (a + b) = padicIntBinomialPow p u a * padicIntBinomialPow p u b) ∧
    (∀ a : ℤ_[p], ‖padicIntBinomialPow p u a - 1‖ = ‖a‖ * ‖u - 1‖) ∧
    ∃ lg : ℤ_[p] → ℤ_[p], Continuous lg ∧
      (∀ x : ℤ_[p], ‖x - 1‖ ≤ (p : ℝ) ^ (-(L : ℤ)) → padicIntBinomialPow p u (lg x) = x) ∧
      (∀ a : ℤ_[p], lg (padicIntBinomialPow p u a) = a)

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
