import Gln.ForMathlib.Elimination.DegreeHeightBounds
import Gln.ForMathlib.Growth.Ackermann
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

theorem Nat.card_divisors_pow_le (k : ℕ) {N : ℕ} (pos : 0 < N) :
    N.divisors.card ^ k ≤ (2 * k) ^ (k * 2 ^ k) * N := by
  obtain rfl | hk := k.eq_zero_or_pos
  · simpa using pos.nat_succ_le
  have local_le (p v : ℕ) (hp : 2 ≤ p) :
      (v + 1) ^ k ≤ (if p < 2 ^ k then k ^ k else 1) * p ^ v := by
    split_ifs with small
    · grw [Nat.add_one_pow_le_pow_self_mul_two_pow, hp]
    · calc (v + 1) ^ k ≤ (2 ^ v) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ ≤ 1 * p ^ v := by grw [pow_right_comm, not_lt.1 small, one_mul]
  have card_le : {p ∈ N.primeFactors | p < 2 ^ k}.card ≤ 2 ^ k :=
    (Finset.card_le_card (t := Finset.range (2 ^ k)) (by grind)).trans (by simp)
  calc N.divisors.card ^ k = ∏ p ∈ N.primeFactors, (N.factorization p + 1) ^ k := by
        rw [Nat.card_divisors pos.ne', Finset.prod_pow]
    _ ≤ ∏ p ∈ N.primeFactors, (if p < 2 ^ k then k ^ k else 1) * p ^ N.factorization p :=
        Finset.prod_le_prod' fun p hp => local_le p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (k ^ k) ^ {p ∈ N.primeFactors | p < 2 ^ k}.card * N := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
          ← Nat.prod_primeFactors_pow_factorization pos.ne']
    _ ≤ (2 * k) ^ (k * 2 ^ k) * N := by
        rw [pow_mul]
        gcongr
        omega

theorem Nat.card_divisors_le_mul_of_le_pow {k N : ℕ} (hk : k ≠ 0) {X : ℝ} (hX : 0 ≤ X)
    (le : N ≤ X ^ k) :
    N.divisors.card ≤ (2 * k) ^ 2 ^ k * X := by
  obtain rfl | pos := N.eq_zero_or_pos
  · simpa using by positivity
  refine le_of_pow_le_pow_left₀ hk (by positivity) ?_
  grw [mul_pow _ X, ← pow_mul', ← le]
  exact_mod_cast Nat.card_divisors_pow_le k pos

theorem Nat.two_pow_card_primeFactors_le {N : ℕ} (pos : 0 < N) :
    2 ^ N.primeFactors.card ≤ N.divisors.card := by
  rw [Nat.card_divisors pos.ne']
  refine Finset.pow_card_le_prod _ _ _ fun p hp => ?_
  have ne : N.factorization p ≠ 0 := Finsupp.mem_support_iff.1 hp
  omega

theorem GrowthScale.le_of_forall_card_divisors_le_imp_le {τ : GrowthScale} {s a N : ℕ}
    (hτ : τ.DimAbsorbs (ack 4))
    (le : ∀ ρ : GrowthScale, ρ.dim = τ.dim → τ s ≤ ρ s → N ≤ 2 ^ ρ s → N.divisors.card ≤ ρ s →
      N ≤ ρ (s + a)) : N ≤ τ (s + a + 100) := by
  obtain rfl | pos := N.eq_zero_or_pos
  · exact Nat.zero_le _
  let X := max (τ s) (max N.divisors.card (Nat.log 2 N + 1))
  have X_le : X ≤ τ.powers X s := τ.le_powers X s
  have le_two_pow : N ≤ 2 ^ τ.powers X s := (Nat.lt_pow_of_log_lt one_lt_two (by omega)).le
  set t := s + a + 5
  have le_pow : N ≤ X ^ τ.dim t := calc
    N ≤ τ.powers X (s + a) := le _ rfl (by omega) le_two_pow (by omega)
    _ ≤ X ^ τ.dim t := hτ.powers_le_pow_dim (le_max_left ..) a
  set k := 2 * τ.dim t
  let C := τ t ^ k + (2 * k) ^ (k * 2 ^ k) + k ^ k
  have sq_le := calc N * N ≤ X ^ k := by grw [pow_mul', sq, ← le_pow]
    _ ≤ τ s ^ k + N.divisors.card ^ k + (Nat.log 2 N + 1) ^ k := by
      obtain eq | eq | eq : X = τ s ∨ X = N.divisors.card ∨ X = Nat.log 2 N + 1 := by omega
      all_goals
        rw [eq]
        omega
    _ ≤ τ t ^ k * N + (2 * k) ^ (k * 2 ^ k) * N + k ^ k * N := by
      gcongr ?_ + ?_ + ?_
      · grw [τ.mono (by omega : s ≤ t), ← Nat.le_mul_of_pos_right _ pos]
      · exact Nat.card_divisors_pow_le k pos
      · grw [Nat.add_one_pow_le_pow_self_mul_two_pow, Nat.pow_log_le_self 2 pos.ne']
    _ = C * N := by ring
  have k_le : k ≤ τ.dim (t + 1) := τ.two_mul_dim_le t
  have exponent_le : k * 2 ^ k ≤ τ.dim (t + 4) :=
    hτ.two_pow_of_ack.mul_le_dim_add_two (s := t + 2) (by small) (hτ.two_pow_of_ack _ _ k_le)
  calc N ≤ C := Nat.le_of_mul_le_mul_right sq_le pos
    _ ≤ τ (t + 95) := by
      unfold C
      small
