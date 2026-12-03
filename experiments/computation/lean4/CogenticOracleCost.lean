import Init

/- Local reconstruction of the positive-denominator comparison in Lemma 8,
   p. 14 of the Cogentic convex-games paper. The dimension bound below is
   the integer consequence of Definition 4 (p. 9) used by this proof. -/
namespace CogenticOracleCost

theorem printed_step_reversed_at_minimum :
    2 * 10^24 * 2^16 < 3 * 10^24 * (2 + 1)^16 := by decide

theorem gap_denominator_lt_dimension (k d : Nat) (hk : 2 ≤ k)
    (hd : 2 * 10^24 * k^16 ≤ d) :
    131072 * (k + 1)^2 * (2 * k + 1) < d := by
  have h₁ : k + 1 ≤ 2 * k := by omega
  have h₂ : 2 * k + 1 ≤ 3 * k := by omega
  have hp : k^3 ≤ k^16 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    131072 * (k + 1)^2 * (2 * k + 1)
        ≤ 131072 * (2 * k)^2 * (3 * k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2)) h₂
    _ = 1572864 * k^3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      change _ = (131072 * 2 * 2 * 3) * (k * k * k)
      ac_rfl
    _ < (2 * 10^24) * k^3 :=
      Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by omega))
    _ ≤ (2 * 10^24) * k^16 := Nat.mul_le_mul_left _ hp
    _ ≤ d := hd

#print axioms printed_step_reversed_at_minimum
#print axioms gap_denominator_lt_dimension
end CogenticOracleCost
