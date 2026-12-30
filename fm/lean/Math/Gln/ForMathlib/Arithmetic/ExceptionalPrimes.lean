import Gln.ForMathlib.Growth.Scale

open Real

def OutsideFewPrimes (B : ℝ) (P : ℕ → Prop) : Prop :=
  ∃ N : ℕ, 0 < N ∧ log N ≤ B ∧ ∀ p, p.Prime → ¬ p ∣ N → P p

theorem GrowthScale.outsideFewPrimes_not_dvd {σ : GrowthScale} {s N : ℕ} (pos : 0 < N)
    (le : N ≤ 2 ^ σ s) :
    OutsideFewPrimes (σ s) (¬ · ∣ N) :=
  ⟨N, pos, σ.log_natCast_le le, fun _ _ => id⟩

theorem outsideFewPrimes_lt (n : ℕ) : OutsideFewPrimes (n * n) (n < ·) := by
  refine ⟨n.factorial, n.factorial_pos, ?_, fun p prime => ?_⟩
  · grw [Nat.factorial_le_pow, Nat.cast_pow, log_pow, log_le_self n.cast_nonneg]
  · simp [prime.dvd_factorial]

theorem GrowthScale.mul_div_le (σ : GrowthScale) {a b : ℕ} {x H : ℝ} (nonneg : 0 ≤ H) (hx : x ≤ σ a)
    (lt : a < b) : x * (H / σ b) ≤ H / σ a := by
  have le :=
    σ.mul_inv_le_inv (σ.le_cast_size_of_level_le (σ.mul_le_cast hx le_rfl (Nat.cast_nonneg _)) lt)
  grw [div_eq_mul_inv, mul_left_comm, le, div_eq_mul_inv]

theorem GrowthScale.mul_add_le {σ : GrowthScale} {s : ℕ} {a b x : ℝ} (nonneg : 0 ≤ x) (ha : a ≤ σ s)
    (hb : b ≤ σ s) :
    a * x + b ≤ σ s * (x + 1) := by
  grw [ha, hb, mul_add_one]

namespace OutsideFewPrimes

variable {B B' : ℝ} {P Q : ℕ → Prop}

theorem mono (h : OutsideFewPrimes B P) (le : B ≤ B') (imp : ∀ p, P p → Q p) :
    OutsideFewPrimes B' Q := by
  obtain ⟨N, pos, log_le, holds⟩ := h
  exact ⟨N, pos, log_le.trans le, fun p prime not_dvd => imp p (holds p prime not_dvd)⟩

theorem and (hP : OutsideFewPrimes B P) (hQ : OutsideFewPrimes B' Q) :
    OutsideFewPrimes (B + B') fun p => P p ∧ Q p := by
  obtain ⟨N, pos, log_le, hP⟩ := hP
  obtain ⟨N', pos', log_le', hQ⟩ := hQ
  refine ⟨N * N', by positivity, ?_, fun p prime not_dvd => ?_⟩
  · grw [Nat.cast_mul, log_mul (by positivity) (by positivity), log_le, log_le']
  · rw [prime.dvd_mul, not_or] at not_dvd
    exact ⟨hP p prime not_dvd.1, hQ p prime not_dvd.2⟩

theorem «forall» {ι : Type*} [Fintype ι] {B : ι → ℝ} {P : ι → ℕ → Prop}
    (h : ∀ i, OutsideFewPrimes (B i) (P i)) : OutsideFewPrimes (∑ i, B i) fun p => ∀ i, P i p := by
  choose N pos log_le holds using h
  refine ⟨∏ i, N i, Finset.prod_pos fun i _ => pos i, ?_, fun p prime not_dvd i => ?_⟩
  · grw [Nat.cast_prod, log_prod fun i _ => mod_cast (pos i).ne', log_le]
  · exact holds i p prime (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) not_dvd)

end OutsideFewPrimes
