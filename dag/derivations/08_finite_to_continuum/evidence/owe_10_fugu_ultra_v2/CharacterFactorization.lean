/-! Independent check of the factorization criterion in Fugu turn 4.
Read a phase in integer numerator units modulo L*N. For dyadic stages,
N = 2^j and L = 2^(m-j). The coarse probe retains b mod N. -/

namespace Owe10FuguAudit

theorem probe_factors_iff (N L u : Nat) (hN : 0 < N) (hL : 0 < L) :
    (∀ b, b < L * N →
      (u * b) % (L * N) = (u * (b % N)) % (L * N)) ↔ L ∣ u := by
  constructor
  · intro factors
    by_cases unit : L = 1
    · simp [unit]
    have nontrivial : 1 < L := by omega
    have inside : N < L * N := by
      simpa using Nat.mul_lt_mul_of_pos_right nontrivial hN
    have equal := factors N inside
    rw [Nat.mod_self, Nat.mul_zero, Nat.zero_mod, Nat.mul_mod_mul_right] at equal
    apply Nat.dvd_of_mod_eq_zero
    rcases Nat.mul_eq_zero.mp equal with zero | zero
    · exact zero
    · omega
  · rintro ⟨k, rfl⟩ b _
    simp only [Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mod]

#print axioms probe_factors_iff

end Owe10FuguAudit
