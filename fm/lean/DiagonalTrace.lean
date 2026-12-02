import RationalQubitCarrier
import BinaryChannel
import AcceptanceLawCollision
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

theorem fixed_acceptance_collision (side : Bool) (r s : _root_.Rat)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hp0 : 0 ≤ acceptanceLaw side .refuted true)
    (hp1 : acceptanceLaw side .refuted true ≤ 1)
    (hq0 : 0 ≤ acceptanceLaw side .unresolved true)
    (hq1 : acceptanceLaw side .unresolved true ≤ 1) :
    RationalQubitCarrier.read (diagDensity (acceptanceLaw side .refuted true) hp0 hp1)
        (diagEffect r s hr0 hr1 hs0 hs1) =
    RationalQubitCarrier.read (diagDensity (acceptanceLaw side .unresolved true) hq0 hq1)
        (diagEffect r s hr0 hr1 hs0 hs1) := by
  apply same_encoded_law_same_read
  exact congrFun (acceptance_collision side) true


theorem fixed_acceptance_collision_unconditional (side : Bool) (r s : _root_.Rat)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ (hp0 : 0 ≤ acceptanceLaw side .refuted true)
      (hp1 : acceptanceLaw side .refuted true ≤ 1)
      (hq0 : 0 ≤ acceptanceLaw side .unresolved true)
      (hq1 : acceptanceLaw side .unresolved true ≤ 1),
    RationalQubitCarrier.read (diagDensity (acceptanceLaw side .refuted true) hp0 hp1)
        (diagEffect r s hr0 hr1 hs0 hs1) =
    RationalQubitCarrier.read (diagDensity (acceptanceLaw side .unresolved true) hq0 hq1)
        (diagEffect r s hr0 hr1 hs0 hs1) := by
  have hp := (both_bernoulli_half side true).1
  have hq := (both_bernoulli_half side true).2
  have hp0 : 0 ≤ acceptanceLaw side .refuted true := by rw [hp]; grind
  have hp1 : acceptanceLaw side .refuted true ≤ 1 := by rw [hp]; grind
  have hq0 : 0 ≤ acceptanceLaw side .unresolved true := by rw [hq]; grind
  have hq1 : acceptanceLaw side .unresolved true ≤ 1 := by rw [hq]; grind
  exact ⟨hp0, hp1, hq0, hq1, fixed_acceptance_collision side r s hr0 hr1 hs0 hs1 hp0 hp1 hq0 hq1⟩

end OmegaCodex.Cosmos.DiagonalTrace
