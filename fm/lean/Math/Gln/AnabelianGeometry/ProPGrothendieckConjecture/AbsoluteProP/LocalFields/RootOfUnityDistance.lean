import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IsUltrametricDist
section
variable {F : Type} [NormedField F] [IsUltrametricDist F]
theorem exists_root_near_one [IsAlgClosed F] {N : ℕ} (hN : (N : F) ≠ 0) (z : F) : ∃ y, y ^ N = z ∧ ‖(N : F)‖ * ‖y - 1‖ ≤ ‖z - 1‖ := by
  rcases eq_or_ne z 1 with rfl | hz
  · exact ⟨1, one_pow _, by simp⟩
  have hz' : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h := (IsAlgClosed.splits (X ^ N - C z : F[X])).eval_derivative_div_eval_of_ne_zero (x := 1) (by simpa using hz')
  have h' : (N : F) / (1 - z) = ((X ^ N - C z : F[X]).roots.map fun z => 1 / (1 - z)).sum := by
    rw [← h]; simp [derivative_X_pow]
  obtain ⟨y, hy, hs⟩ := exists_norm_multiset_sum_le (X ^ N - C z : F[X]).roots (f := fun z => 1 / (1 - z))
  have hy' : y ^ N = z := by
    have := isRoot_of_mem_roots (hy fun h0 => div_ne_zero hN hz' (by rw [h', h0]; simp))
    simpa [sub_eq_zero] using this
  have h1 : 1 - y ≠ 0 := fun h => hz (by rw [← hy', ← sub_eq_zero.1 h, one_pow])
  refine ⟨y, hy', ?_⟩
  rw [← h', norm_div, norm_div, norm_one, div_le_div_iff₀ (norm_pos_iff.2 hz') (norm_pos_iff.2 h1), one_mul] at hs
  rwa [norm_sub_rev y, norm_sub_rev z]
theorem norm_eq_one_of_norm_sub_one_lt_one₅ {y : F} (h : ‖y - 1‖ < 1) : ‖y‖ = 1 := by
  have := norm_add_eq_max_of_norm_ne_norm (x := y - 1) (y := 1) (by rw [norm_one]; exact h.ne)
  rwa [sub_add_cancel, norm_one, max_eq_right h.le] at this
theorem norm_pow_sub_one_le₃ {y : F} (h : ‖y - 1‖ < 1) (n : ℕ) : ‖y ^ n - 1‖ ≤ ‖y - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : y ^ (n + 1) - 1 = y * (y ^ n - 1) + (y - 1) := by ring
    rw [this]
    exact (norm_add_le_max _ _).trans (max_le (by rwa [norm_mul, norm_eq_one_of_norm_sub_one_lt_one₅ h, one_mul]) le_rfl)
theorem rootOfUnity_eq_one_of_norm_sub_one_le {r : ℝ} (h1 : r < 1) (hr : ∀ l : ℕ, l.Prime → r < ‖(l : F)‖) (N : ℕ) : N ≠ 0 → ∀ y : F, ‖y - 1‖ ≤ r → y ^ N = 1 → y = 1 := by
  induction N using induction_on_primes with
  | zero => exact fun h => (h rfl).elim
  | one => intro _ y _ h; rwa [pow_one] at h
  | prime_mul l a hl ih =>
    intro h0 y hy h
    have h2 := ih (right_ne_zero_of_mul h0) (y ^ l) ((norm_pow_sub_one_le₃ (hy.trans_lt h1) l).trans hy) (by rw [← pow_mul, h])
    by_contra hne
    have h3 : ∑ i ∈ Finset.range l, y ^ i = 0 := by
      have := mul_geom_sum y l
      rw [h2, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
    have h4 : ‖∑ i ∈ Finset.range l, (y ^ i - 1)‖ ≤ r := norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans hy) fun i _ => (norm_pow_sub_one_le₃ (hy.trans_lt h1) i).trans hy
    rw [Finset.sum_sub_distrib, h3] at h4
    exact (hr l hl).not_ge (by simpa using h4)
end
theorem norm_natCast_eq_padic_norm (p : ℕ) [Fact p.Prime] (m : ℕ) : ‖(m : Qb p)‖ = ‖(m : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']

theorem l5_holds : L5 := by
  intro p hp n m z hm hz
  have hm1 : ∀ m : ℕ, ¬ p ∣ m → ‖(m : Qb p)‖ = 1 := fun m hm => by
    rw [norm_natCast_eq_padic_norm, Padic.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd]; exact hm
  have p1 : ‖(p : Qb p)‖ < 1 := by rw [norm_natCast_eq_padic_norm]; exact Padic.norm_p_lt_one
  have p0 : 0 < ‖(p : Qb p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have p2 : ‖(p : Qb p)‖ ^ 2 < ‖(p : Qb p)‖ := by nlinarith
  have hN : m * p ^ n ≠ 0 := mul_ne_zero (fun h => hm (h ▸ dvd_zero p)) (pow_ne_zero _ hp.out.ne_zero)
  obtain ⟨y, hy, hb⟩ := exists_root_near_one (F := Qb p) (Nat.cast_ne_zero.2 hN) z
  have hb' : ‖y - 1‖ ≤ ‖(p : Qb p)‖ ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hm1 m hm, one_mul] at hb
    exact le_of_mul_le_mul_left (by rw [← pow_add]; exact hb.trans hz) (pow_pos p0 n)
  refine ⟨y, hy, hb', fun g hg => ?_⟩
  have y1 := norm_eq_one_of_norm_sub_one_lt_one₅ (hb'.trans_lt (p2.trans p1))
  have y0 : y ≠ 0 := norm_pos_iff.1 (y1 ▸ one_pos)
  have hg1 : ‖g y - 1‖ = ‖y - 1‖ := by
    have : ‖y - 1‖ = ‖g (y - 1)‖ := spectralNorm_eq_of_equiv g (y - 1)
    rw [this, map_sub, map_one]
  refine (div_eq_one_iff_eq y0).1 (rootOfUnity_eq_one_of_norm_sub_one_le (p2.trans p1) (fun l hl => ?_) _ hN _ ?_ ?_)
  · by_cases h : p ∣ l
    · rw [← (Nat.prime_dvd_prime_iff_eq hp.out hl).1 h]; exact p2
    · rw [hm1 l h]; exact p2.trans p1
  · have : g y / y - 1 = (g y - 1 + -(y - 1)) / y := by field_simp; ring
    rw [this, norm_div, y1, div_one]
    exact (norm_add_le_max _ _).trans (by rw [hg1, norm_neg, max_self]; exact hb')
  · rw [div_pow, ← map_pow, hy, hg, div_self (hy ▸ pow_ne_zero _ y0)]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
