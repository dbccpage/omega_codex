import Std

/-!
# Aleph.«1.2.0.0.6.BinaryChannel»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/BinaryChannel.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.6.BinaryChannel` is a filing address.
-/

/-!
# Binary stochastic channel over the rationals

The input true probability is p. The channel returns true with probability r
on false input and s on true input. The parameters vary independently in
the unit interval. The model supplies a finite stochastic law.
-/

namespace OmegaCodex.Cosmos.BinaryChannel

/-- Probability of true after a Bernoulli input with parameter p passes
through a channel with true-output probabilities r and s for false and true. -/
def output (r s p : Rat) : Rat := (1-p)*r+p*s

def complement (r s p : Rat) : Rat := (1-p)*(1-r)+p*(1-s)

theorem law (r s p : Rat)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ output r s p ∧ 0 ≤ complement r s p ∧
      output r s p + complement r s p = 1 := by
  have hp : 0 ≤ 1-p := by grind
  have hr : 0 ≤ 1-r := by grind
  have hs : 0 ≤ 1-s := by grind
  refine ⟨Rat.add_nonneg (Rat.mul_nonneg hp hr0) (Rat.mul_nonneg hp0 hs0),
    Rat.add_nonneg (Rat.mul_nonneg hp hr) (Rat.mul_nonneg hp0 hs), ?_⟩
  unfold output complement
  grind

theorem affine (r s p : Rat) : output r s p = r + p*(s-r) := by
  unfold output
  grind

theorem affine_inputs (r s p q t : Rat) :
    output r s ((1-t)*p+t*q) =
      (1-t)*output r s p + t*output r s q := by
  unfold output
  grind

theorem identity (p : Rat) : output 0 1 p = p := by
  unfold output
  grind

theorem flip (p : Rat) : output 1 0 p = 1-p := by
  unfold output
  grind

theorem constant_true (p : Rat) : output 1 1 p = 1 ∧ complement 1 1 p = 0 := by
  unfold output complement
  grind

theorem constant_true_excludes_row_sum : (1 : Rat)+1 ≠ 1 := by grind

theorem midpoint_collision :
    output 0 1 (1/2) = output 1 0 (1/2) := by
  unfold output
  grind

end OmegaCodex.Cosmos.BinaryChannel
