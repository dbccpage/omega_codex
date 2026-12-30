import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part12

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter
theorem exists_factorization_coprime_part (Q e : ℕ) (h : e ≠ 0) : ∃ a b, e = a * b ∧ b.Coprime Q ∧ ∀ q, q.Prime → q ∣ a → q ∣ Q := by
  induction e using induction_on_primes with
  | zero => exact absurd rfl h
  | one => exact ⟨1, 1, rfl, by simp, fun q o i => absurd i o.not_dvd_one⟩
  | prime_mul r e o i =>
    obtain ⟨a, b, rfl, c, d⟩ := i (right_ne_zero_of_mul h)
    by_cases k : r ∣ Q
    · exact ⟨r * a, b, by ring, c, fun q x y => (x.dvd_mul.1 y).elim (fun z => (Nat.prime_dvd_prime_iff_eq x o).1 z ▸ k) (d q x)⟩
    · exact ⟨a, r * b, by ring, Nat.Coprime.mul_left (o.coprime_iff_not_dvd.2 k) c, d⟩
theorem numericalInequalityStatement_holds : NumericalInequalityStatement := by
  rintro p M ν e hp p2 pn ⟨e₁, he⟩
  have n0 : M * ν * e ≠ 0 := fun o => pn (o ▸ dvd_zero p)
  obtain ⟨a, b, ab, cb, qa⟩ := exists_factorization_coprime_part (M * ν) e (right_ne_zero_of_mul n0)
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel] at he ⊢
  simp only [ab, mul_ne_zero_iff] at n0
  obtain ⟨⟨M0, ν0⟩, a0, b0⟩ := n0
  have r0 : r ≠ 0 := by omega
  have cp : ∀ i, IsCoprime (((r + 1) ^ i * b : ℕ) : ℤ) (M * ν : ℕ) := fun i => Nat.isCoprime_iff_coprime.2 (Nat.Coprime.mul_left ((hp.coprime_iff_not_dvd.2 fun o => pn (o.mul_right e)).pow_left i) cb)
  have ab' : (e : ℚ) = a * b := by exact_mod_cast ab
  have he' : (e₁ : ℚ) = a * b / r := by rw [← ab', he]; push_cast; field_simp
  refine ⟨ν * M * a, fun o => pn (o.trans ⟨b, by rw [ab]; ring⟩), ⟨ν * a, by ring⟩, fun q x y => (x.dvd_mul.1 y).elim (mul_comm ν M ▸ id) (qa q x), (r + 1) / (ν * a), ?_, fun A B i i' s hA hs => ?_⟩
  · rintro u k ⟨α, β, h⟩
    obtain ⟨u', hu⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg α (show ((ν * M * a : ℕ) : ℤ) ≠ 0 by positivity))
    have := Int.emod_add_mul_ediv α (ν * M * a : ℕ)
    generalize α / (ν * M * a : ℕ) = w at this
    rw [hu] at this
    refine ⟨M * e * (r + 1) ^ (k + 1) * u', r * M * (-β - u * w), ?_⟩
    have h' := congrArg (Int.cast : ℤ → ℚ) (this ▸ h)
    push_cast at h' ⊢
    rw [ab', add_sub_cancel_right]
    field_simp
    linear_combination (r + 1) ^ (k + 1) * h'
  push_cast at hs cp ⊢
  rw [add_sub_cancel_right, ← eq_div_iff (by positivity)] at hs
  refine ⟨⟨(r + 1) ^ (i' + 1) * b + ν * ((r + 1) ^ (i' + 1) * A * e₁ + B * e * (r + 1) ^ i), i + i' + 1, (cp _).of_mul_right_right.add_mul_left_left _, by push_cast; rw [hs, he', ab']; field_simp; ring⟩, fun _ ε ε0 => ?_⟩
  obtain ⟨j, hj⟩ := ((tendsto_add_atTop_nat (i + i' + 1)).eventually (((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < r + 1 by simp; positivity)).const_div_atTop M).eventually_lt_const ε0)).exists
  obtain ⟨y, hy⟩ : ∃ y : ℚ, y = (r + 1) ^ (j + i' + 1) / (M * ν * a) := ⟨_, rfl⟩
  have y0 : 0 ≤ y := hy ▸ by positivity
  have y1 := Nat.floor_le y0
  have y2 := Nat.lt_floor_add_one y
  generalize ⌊y⌋₊ = w at y1 y2
  refine ⟨j + (i + i' + 1), by omega, A * (r + 1) ^ (j + i' + 1) + r * (B * (r + 1) ^ (j + i) + M * (w + 1)), ?_, fun t ht => ?_⟩
  · exact ((hA.mul ((show r + 1 ≡ 1 [MOD r] by simp).pow (j + i' + 1))).add (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right r _))).trans (by rw [one_pow]; rfl)
  have t1 : t = M / (r + 1) ^ (j + (i + i' + 1)) * (w + 1 - y) := by rw [ht, hs, hy, add_sub_cancel_right]; push_cast; field_simp; ring
  refine ⟨t1 ▸ mul_pos (by positivity) (sub_pos.2 y2), lt_of_le_of_lt ?_ hj, -((r + 1) ^ (j + i' + 1) * b) + ν * M * ((w + 1) * e), j + (i + i' + 1), (mul_comm (M : ℤ) ν ▸ cp _).neg_left.add_mul_left_left _, by
    rw [t1, hy]; push_cast; rw [ab']; field_simp; ring⟩
  have : t ≤ M / (r + 1) ^ (j + (i + i' + 1)) := t1 ▸ mul_le_of_le_one_right (by positivity) (by linarith)
  simpa using (Rat.cast_le (K := ℝ)).2 this
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
