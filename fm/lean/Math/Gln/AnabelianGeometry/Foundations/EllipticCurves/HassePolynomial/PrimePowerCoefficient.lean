import Mathlib

namespace PadicSections.G.LtHsB
open Polynomial

variable {F : Type} [Field F]

theorem coeff_pow_char (p : ℕ) [hp : Fact p.Prime] [CharP F p] (G : F[X]) (j : ℕ) (hj : ¬ p ∣ j) :
    (G ^ p).coeff j = 0 := by
  rw [← map_frobenius_expand (R := F) (p := p) G, coeff_map, coeff_expand hp.out.pos, if_neg hj, map_zero]

theorem arith (p h i t Q : ℕ) (hph : p = 2 * h + 1) (hh : 1 ≤ h) (hi : i ≤ 3 * h)
    (he : i + p * t = p * Q - 1) (hQ : 1 ≤ Q) : i = p - 1 := by
  have hpQ : p ≤ p * Q := Nat.le_mul_of_pos_right p hQ
  have e : p * t + (i + 1) = p * Q := by omega
  have hd : p ∣ i + 1 := (Nat.dvd_add_right (dvd_mul_right p t)).mp (e ▸ dvd_mul_right p Q)
  obtain ⟨w, hw⟩ := hd
  rcases w with _ | _ | w
  · omega
  · omega
  · have : p * (w + 1 + 1) ≥ 2 * p := by nlinarith
    omega

theorem coeff_q (p : ℕ) [hp : Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) (b : F)
    (hH : ((X * (X - 1) * (X - C b)) ^ ((p - 1) / 2)).coeff (p - 1) = 0) (n : ℕ) (hn : 1 ≤ n) :
    ((X * (X - 1) * (X - C b)) ^ ((p ^ n - 1) / 2)).coeff (p ^ n - 1) = 0 := by
  obtain ⟨h, hph⟩ := (hp.out.eq_two_or_odd').resolve_left hp2
  have hh : 1 ≤ h := by have := hp.out.two_le; omega
  have hh2 : (p - 1) / 2 = h := by omega
  rw [hh2] at hH
  set f : F[X] := X * (X - 1) * (X - C b) with hf
  have hdf : f.natDegree ≤ 3 := by rw [hf]; compute_degree
  have hdfh : (f ^ h).natDegree ≤ 3 * h := by
    have := natDegree_pow_le_of_le h hdf; rw [mul_comm]; exact this
  set Q := p ^ (n - 1) with hQ
  have hq : p ^ n = p * Q := by rw [hQ, ← pow_succ']; congr 1; omega
  have hQodd : Odd Q := by rw [hQ]; exact Odd.pow ⟨h, hph⟩
  obtain ⟨s, hs⟩ := hQodd
  have hQ1 : 1 ≤ Q := by omega
  have hexp : (p ^ n - 1) / 2 = p * s + h := by
    rw [hq, hs]
    have : p * (2 * s + 1) = 2 * (p * s) + p := by ring
    rw [this]; omega
  rw [hexp, hq, pow_add, pow_mul', mul_comm, coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  have hij' : i + j = p * Q - 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  simp only
  by_cases hj : p ∣ j
  · obtain ⟨t, rfl⟩ := hj
    by_cases hi : i ≤ 3 * h
    · have := arith p h i t Q hph hh hi hij' hQ1
      rw [this, hH, zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  · rw [coeff_pow_char p _ j hj, mul_zero]

end PadicSections.G.LtHsB
