import RationalQubitCarrier
import Aleph.«1.2.0.0.6.BinaryChannel»
import Aleph.«1.2.0.0.3.AcceptanceLawCollision»
open OmegaCodex.Cosmos.RationalQubitCarrier
open OmegaCodex.Cosmos.BinaryChannel
open OmegaCodex.Cosmos.OccasionNameVerdict
open OmegaCodex.Cosmos.AcceptanceLawCollision

namespace OmegaCodex.Cosmos.DiagonalTrace
theorem diagonal_agreement (p r s : _root_.Rat)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    RationalQubitCarrier.read (diagDensity p hp0 hp1) (diagEffect r s hr0 hr1 hs0 hs1) =
      output r s p := by
  rw [read_formula]
  simp [diagDensity, diagEffect, diag, output]
  grind

theorem same_encoded_law_same_read (p q r s : _root_.Rat)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (same : p = q) :
    RationalQubitCarrier.read (diagDensity p hp0 hp1) (diagEffect r s hr0 hr1 hs0 hs1) =
    RationalQubitCarrier.read (diagDensity q hq0 hq1) (diagEffect r s hr0 hr1 hs0 hs1) := by
  rw [diagonal_agreement, diagonal_agreement, same]

private def densityAtHalf (p : _root_.Rat) (half : p = 1/2) : Density :=
  diagDensity p (by rw [half]; decide +kernel) (by rw [half]; decide +kernel)

theorem fixed_acceptance_collision (side : Bool) (r s : _root_.Rat)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let effect := diagEffect r s hr0 hr1 hs0 hs1
    RationalQubitCarrier.read
        (densityAtHalf (acceptanceLaw side .refuted true) (both_bernoulli_half side true).1) effect =
      RationalQubitCarrier.read
        (densityAtHalf (acceptanceLaw side .unresolved true) (both_bernoulli_half side true).2) effect := by
  apply same_encoded_law_same_read
  exact congrFun (acceptance_collision side) true

end OmegaCodex.Cosmos.DiagonalTrace
