import Init

set_option autoImplicit false

/-!
# One signed step past the divisor form of `(log n)^2`

This file does not restate the hyperbola split of `ψ_χ`. It keeps the formal
logarithms signed through the square identity, then names the first inequality.

For a prime, the double sum is zero and the square is `L * L`. For two formal
prime logarithms `Lp` and `Lq`, the cross term is `Lp * Lq + Lq * Lp` and
`(Lp + Lq)^2` closes. The exact range is those two shapes: one prime, and a
product of two distinct formal primes. It is not a sum up to `x`.

The first sign drop is `first_sign_drop`: for every rational `w` with `0 ≤ w`,
`-w ≤ w`. That replaces a signed character term by a modulus comparison. It is
not a bound on the remainder `R`.

Complex change: the mod-5 character with `χ(2) = i`, `χ(3) = -i`, `χ(4) = -1`,
`χ(1) = 1`, and `χ(0) = 0`, written as rational pairs. The product `χ(2)χ(3)`
equals `χ(1)` on both components. That identity stays an equality.

Imprimitive change: the principal character modulo 4 sends every even integer
to `0`, including `2`, while the von Mangoldt identity at `2` is still
`0 + log 2 = log 2`. The displayed finite sum therefore omits the term at 2. An Euler product identity would also require a theorem about the L-function.
The Lambda identity itself is unchanged.
-/

namespace GRH.SignedStep

/-- A complex value as a pair of rationals. -/
structure Gauss where
  re : Rat
  im : Rat

def cmul (z w : Gauss) : Gauss where
  re := z.re * w.re - z.im * w.im
  im := z.re * w.im + z.im * w.re

/-- Mod-5 character: `1 ↦ 1`, `2 ↦ i`, `3 ↦ -i`, `4 ↦ -1`, and `0` on multiples of 5. -/
def chi5 (n : Nat) : Gauss :=
  match n % 5 with
  | 1 => { re := 1, im := 0 }
  | 2 => { re := 0, im := 1 }
  | 3 => { re := 0, im := -1 }
  | 4 => { re := -1, im := 0 }
  | _ => { re := 0, im := 0 }

/-- Principal character modulo 4: zero on evens, one on odds. -/
def chiPrincipalMod4 (n : Nat) : Rat :=
  if n % 2 = 0 then 0 else 1

theorem prime_double_sum_is_zero (L : Rat) :
    L * (0 : Rat) + (0 : Rat) * L = 0 := by grind

theorem prime_square_keeps_signs (L : Rat) :
    (L + 0) * (L + 0) = L * L + (L * 0 + 0 * L) := by grind

theorem split_prime_square (Lp Lq : Rat) :
    (Lp + Lq) * (Lp + Lq) = Lp * Lp + Lq * Lq + (Lp * Lq + Lq * Lp) := by grind

theorem square_keeps_the_sign (L : Rat) : (-L) * (-L) = L * L := by grind

/-- First sign drop. Exact range: every rational `w` with `0 ≤ w`.
Replacing the signed term `-w` by this comparison is not a bound on `R`. -/
theorem first_sign_drop (w : Rat) (hw : 0 ≤ w) : -w ≤ w := by grind

theorem chi5_mul_two_three_re : (cmul (chi5 2) (chi5 3)).re = (chi5 1).re := by
  unfold cmul chi5
  grind

theorem chi5_mul_two_three_im : (cmul (chi5 2) (chi5 3)).im = (chi5 1).im := by
  unfold cmul chi5
  grind

theorem chi5_square_two_re : (cmul (chi5 2) (chi5 2)).re = (chi5 4).re := by
  unfold cmul chi5
  grind

theorem chi5_square_two_im : (cmul (chi5 2) (chi5 2)).im = (chi5 4).im := by
  unfold cmul chi5
  grind

theorem chi5_two_modulus_sq :
    (chi5 2).re * (chi5 2).re + (chi5 2).im * (chi5 2).im = 1 := by
  unfold chi5
  grind

theorem chi_mod4_at_one : chiPrincipalMod4 1 = 1 := by decide

theorem chi_mod4_at_two : chiPrincipalMod4 2 = 0 := by decide

theorem lambda_identity_unchanged (log2 : Rat) : (0 : Rat) + log2 = log2 := by grind

theorem imprimitive_weighted_sum (log2 : Rat) :
    chiPrincipalMod4 1 * (0 : Rat) + chiPrincipalMod4 2 * log2 = 0 := by
  rw [chi_mod4_at_one, chi_mod4_at_two]
  grind

theorem imprimitive_drops_euler (log2 : Rat) (h : log2 ≠ 0) :
    chiPrincipalMod4 1 * (0 : Rat) + chiPrincipalMod4 2 * log2 ≠ log2 := by
  have hsum := imprimitive_weighted_sum log2
  rw [hsum]
  grind

end GRH.SignedStep

#print axioms GRH.SignedStep.prime_double_sum_is_zero
#print axioms GRH.SignedStep.prime_square_keeps_signs
#print axioms GRH.SignedStep.split_prime_square
#print axioms GRH.SignedStep.square_keeps_the_sign
#print axioms GRH.SignedStep.first_sign_drop
#print axioms GRH.SignedStep.chi5_mul_two_three_re
#print axioms GRH.SignedStep.chi5_mul_two_three_im
#print axioms GRH.SignedStep.chi5_square_two_re
#print axioms GRH.SignedStep.chi5_square_two_im
#print axioms GRH.SignedStep.chi5_two_modulus_sq
#print axioms GRH.SignedStep.chi_mod4_at_one
#print axioms GRH.SignedStep.chi_mod4_at_two
#print axioms GRH.SignedStep.lambda_identity_unchanged
#print axioms GRH.SignedStep.imprimitive_weighted_sum
#print axioms GRH.SignedStep.imprimitive_drops_euler

#eval IO.println s!"signed_square_kept prime_and_two_primes first_sign_drop=-w<=w exact_range=every_Rat_w_with_0_le_w not_a_bound_on_R complex_change chi5_2=({(GRH.SignedStep.chi5 2).re},{(GRH.SignedStep.chi5 2).im}) chi5_3=({(GRH.SignedStep.chi5 3).re},{(GRH.SignedStep.chi5 3).im}) chi5_4=({(GRH.SignedStep.chi5 4).re},{(GRH.SignedStep.chi5 4).im}) mul_2_3=({(GRH.SignedStep.cmul (GRH.SignedStep.chi5 2) (GRH.SignedStep.chi5 3)).re},{(GRH.SignedStep.cmul (GRH.SignedStep.chi5 2) (GRH.SignedStep.chi5 3)).im}) component_identity_kept imprimitive_change chi_mod4_1={GRH.SignedStep.chiPrincipalMod4 1} chi_mod4_2={GRH.SignedStep.chiPrincipalMod4 2} lambda_identity_unchanged finite_even_term_zero"
