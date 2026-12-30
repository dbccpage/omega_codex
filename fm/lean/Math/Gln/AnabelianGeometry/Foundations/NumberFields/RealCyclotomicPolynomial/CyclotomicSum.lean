import Mathlib
noncomputable section
open Polynomial
namespace PadicSections.G.CyclotomicSum

theorem step (p q : ℤ[X]) (N : ℕ) (hp : p.Monic) (hpd : p.natDegree = N + 1) (hq : q.natDegree ≤ N) :
    (X * p - C 1 * q).Monic ∧ (X * p - C 1 * q).natDegree = N + 2 := by
  have h1 : (X * p).Monic := monic_X.mul hp
  have h2 : (X * p).natDegree = N + 2 := by
    rw [monic_X.natDegree_mul hp, natDegree_X, hpd]; ring
  have h3 : (C 1 * q).natDegree < (X * p).natDegree := by
    rw [h2]; exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)
  refine ⟨h1.sub_of_left (degree_lt_degree h3), ?_⟩
  rw [natDegree_sub_eq_left_of_natDegree_lt h3, h2]

theorem dk : ∀ n : ℕ, (dickson 1 (1 : ℤ) (n + 1)).Monic ∧ (dickson 1 (1 : ℤ) (n + 1)).natDegree = n + 1
  | 0 => by simp [dickson_one]
  | 1 => by
    have := step (dickson 1 (1 : ℤ) 1) (dickson 1 (1 : ℤ) 0) 0 (by simp [dickson_one]) (by simp [dickson_one])
      (by rw [dickson_zero]; exact (natDegree_sub_le _ _).trans (by simp))
    rw [show (1 : ℕ) + 1 = 0 + 2 from rfl, dickson_add_two]; exact this
  | n + 2 => by
    have a := dk (n + 1)
    have b := dk n
    have := step _ _ (n + 1) a.1 a.2 b.2.le
    rw [show n + 2 + 1 = n + 1 + 2 by ring, dickson_add_two]
    rw [show n + 1 + 1 = n + 2 by ring] at this ⊢
    simpa [show n + 1 + 2 = n + 3 by ring] using this

def P (t e : ℕ) : ℤ[X] := 1 + ∑ s ∈ Finset.range t, dickson 1 (1 : ℤ) (e * (s + 1))

theorem P_monic (t e : ℕ) (he : 1 ≤ e) : (P (t + 1) e).Monic ∧ (P (t + 1) e).natDegree = e * (t + 1) := by
  have hD := dk (e * (t + 1) - 1)
  rw [show e * (t + 1) - 1 + 1 = e * (t + 1) by
    have : 1 ≤ e * (t + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity); omega] at hD
  have hr : (1 + ∑ s ∈ Finset.range t, dickson 1 (1 : ℤ) (e * (s + 1))).natDegree ≤ e * t := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    have := (dk (e * (s + 1) - 1)).2
    rw [show e * (s + 1) - 1 + 1 = e * (s + 1) by
      have : 1 ≤ e * (s + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity); omega] at this
    rw [this]; exact Nat.mul_le_mul_left _ (by omega)
  have hlt : (1 + ∑ s ∈ Finset.range t, dickson 1 (1 : ℤ) (e * (s + 1))).natDegree
      < (dickson 1 (1 : ℤ) (e * (t + 1))).natDegree := by rw [hD.2]; nlinarith
  have heq : P (t + 1) e = dickson 1 (1 : ℤ) (e * (t + 1)) + (1 + ∑ s ∈ Finset.range t, dickson 1 (1 : ℤ) (e * (s + 1))) := by
    simp only [P, Finset.sum_range_succ]; ring
  rw [heq]
  refine ⟨hD.1.add_of_left (degree_lt_degree hlt), ?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, hD.2]

theorem gs {R : Type} [CommRing R] (a b : R) (h : a * b = 1) : ∀ t : ℕ,
    ∑ k ∈ Finset.range (2 * t + 1), a ^ k = a ^ t * (1 + ∑ s ∈ Finset.range t, (a ^ (s + 1) + b ^ (s + 1)))
  | 0 => by simp
  | t + 1 => by
    have ih := gs a b h t
    have hab : a ^ (t + 1) * b ^ (t + 1) = 1 := by rw [← mul_pow, h, one_pow]
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ',
      Finset.sum_range_succ _ t]
    have : ∑ k ∈ Finset.range (2 * t + 1), a ^ (k + 1) = a * ∑ k ∈ Finset.range (2 * t + 1), a ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, ih]
    linear_combination (-1 : R) * hab

theorem aeval_P {R : Type} [CommRing R] (x y : R) (h : x * y = 1) (t e : ℕ) :
    aeval (x + y) (P t e) = 1 + ∑ s ∈ Finset.range t, ((x ^ e) ^ (s + 1) + (y ^ e) ^ (s + 1)) := by
  simp only [P, map_add, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [aeval_def, eval₂_eq_eval_map, map_dickson, map_one, dickson_one_one_eval_add_inv x y h, pow_mul, pow_mul]

theorem key {R : Type} [CommRing R] (x y : R) (h : x * y = 1) (t e : ℕ) :
    (x ^ e) ^ t * aeval (x + y) (P t e) = ∑ k ∈ Finset.range (2 * t + 1), (x ^ e) ^ k := by
  rw [aeval_P x y h, gs (x ^ e) (y ^ e) (by rw [← mul_pow, h, one_pow]) t]

end PadicSections.G.CyclotomicSum
