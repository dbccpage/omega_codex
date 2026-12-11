import Aleph.«1.2.0.0.6.BinaryChannel»
import Aleph.«1.2.0.0.3.AcceptanceLawCollision»

/-!
# Aleph.«1.2.0.0.8.BinaryLawDistinction»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/BinaryLawDistinction.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.8.BinaryLawDistinction` is a filing address.
-/


/-! Equality of complete Bernoulli laws through a fixed binary channel. -/

namespace OmegaCodex.Cosmos.BinaryLawDistinction

open BinaryChannel AcceptanceLawCollision

theorem output_difference (r s p q : Rat) :
    output r s p - output r s q = (s-r)*(p-q) := by
  rw [affine, affine]
  grind

theorem output_eq_iff (r s p q : Rat) :
    output r s p = output r s q ↔ r = s ∨ p = q := by
  have d := output_difference r s p q
  constructor
  · intro h
    have zero : (s-r)*(p-q) = 0 := by grind
    rcases Rat.mul_eq_zero.mp zero with left | right <;> grind
  · rintro (h | h) <;> grind

theorem output_ne_iff (r s p q : Rat) :
    output r s p ≠ output r s q ↔ r ≠ s ∧ p ≠ q := by
  have h := output_eq_iff r s p q
  grind

/-- The same normalized bit law gives the same law after any fixed channel.
The reader may inspect either output coordinate. -/
theorem collision_through_channel (side : Bool) (r s : Rat) :
    (fun b : Bool => if b then output r s (acceptanceLaw side .refuted true)
      else complement r s (acceptanceLaw side .refuted true)) =
    (fun b : Bool => if b then output r s (acceptanceLaw side .unresolved true)
      else complement r s (acceptanceLaw side .unresolved true)) :=
  downstream_collision side (fun law (b : Bool) => if b then output r s (law true) else complement r s (law true))

/-- A fixed noisy channel can distinguish two full input laws even though both
single outputs can arise from either of the two point preparations. -/
theorem overlapping_outputs :
    output (1/4) (3/4) 0 ≠ output (1/4) (3/4) 1 ∧
    (∀ b : Bool, let p := if b then (1 : Rat) else 0
      0 < output (1/4) (3/4) p ∧ 0 < complement (1/4) (3/4) p) := by decide +kernel

end OmegaCodex.Cosmos.BinaryLawDistinction
