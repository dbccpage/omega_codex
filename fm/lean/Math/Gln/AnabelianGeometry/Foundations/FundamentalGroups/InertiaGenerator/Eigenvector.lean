import Mathlib

namespace PadicSections
namespace G

open Finset

theorem sum_range_succ_shift_of_eq {M : Type} [AddCommGroup M] (f : ℕ → M) (n : ℕ) (h : f n = f 0) :
    ∑ s ∈ range n, f (s + 1) = ∑ s ∈ range n, f s := by
  have h1 := Finset.sum_range_succ f n
  have h2 := Finset.sum_range_succ' f n
  rw [h] at h1
  rw [h1] at h2
  exact (add_right_cancel h2).symm

theorem exists_eigenvector_primitiveRoot_pow {T K : Type} [Field T] [Field K] (i : K →+* T) (ρ : T ≃+* T)
    (hc : ∀ c : K, ρ (i c) = i c) {N : ℕ} {z : K} (hz : IsPrimitiveRoot z N) (hN : (N : K) ≠ 0)
    {x : T} (hx : (⇑ρ)^[N] x = x) (hne : ρ x ≠ x) :
    ∃ y : T, y ≠ 0 ∧ ∃ j : ℕ, 0 < j ∧ j < N ∧ ρ y = i (z ^ j) * y := by
  classical
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  set u : K := z ^ (N - 1) with hu
  have huN : u ^ N = 1 := by rw [hu, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hzu : z * u = 1 := by
    rw [hu, ← pow_succ', Nat.sub_add_cancel hN0, hz.pow_eq_one]
  have huprim : IsPrimitiveRoot u N :=
    hz.pow_of_coprime _ (by
      have : N - 1 + 1 = N := Nat.sub_add_cancel hN0
      rw [Nat.coprime_comm, ← this]
      simp)
  let P : ℕ → T := fun j => ∑ s ∈ range N, i (u ^ (j * s)) * (⇑ρ)^[s] x
  have hP : ∀ j, ρ (P j) = i (z ^ j) * P j := by
    intro j
    let f : ℕ → T := fun s => i (u ^ (j * s)) * (⇑ρ)^[s] x
    have hf : f N = f 0 := by
      show i (u ^ (j * N)) * (⇑ρ)^[N] x = i (u ^ (j * 0)) * (⇑ρ)^[0] x
      rw [hx, mul_zero, pow_zero, mul_comm j N, pow_mul, huN, one_pow, Function.iterate_zero_apply]
    have hsh := sum_range_succ_shift_of_eq f N hf
    have e1 : ∀ s, ρ (i (u ^ (j * s)) * (⇑ρ)^[s] x) = i (z ^ j) * f (s + 1) := fun s => by
      show ρ (i (u ^ (j * s)) * (⇑ρ)^[s] x) = i (z ^ j) * (i (u ^ (j * (s + 1))) * (⇑ρ)^[s + 1] x)
      rw [map_mul, hc, ← Function.iterate_succ_apply' (⇑ρ) s x, ← mul_assoc, ← map_mul]
      congr 2
      calc u ^ (j * s) = u ^ (j * s) * (z * u) ^ j := by rw [hzu, one_pow, mul_one]
        _ = z ^ j * u ^ (j * (s + 1)) := by ring
    show ρ (∑ s ∈ range N, f s) = i (z ^ j) * ∑ s ∈ range N, f s
    rw [map_sum, Finset.sum_congr rfl (fun s _ => e1 s), ← mul_sum, hsh]
  have hsum : ∑ j ∈ range N, P j = (N : T) * x := by
    simp only [P]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro s hs hs0
      rw [← Finset.sum_mul]
      have hus : u ^ s ≠ 1 := by
        intro h
        have := huprim.dvd_of_pow_eq_one s h
        have hsN : s < N := Finset.mem_range.1 hs
        exact hs0 (Nat.eq_zero_of_dvd_of_lt this hsN)
      have : ∑ j ∈ range N, u ^ (j * s) = 0 := by
        simp_rw [mul_comm _ s, pow_mul]
        rw [geom_sum_eq hus, ← pow_mul, mul_comm, pow_mul, huN, one_pow, sub_self, zero_div]
      simp_rw [← map_sum, this, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 hN0) h
  by_contra hcon
  push Not at hcon
  have hzero : ∀ j ∈ range N, j ≠ 0 → P j = 0 := by
    intro j hj hj0
    by_contra hPj
    exact hcon (P j) hPj j (Nat.pos_of_ne_zero hj0) (Finset.mem_range.1 hj) (hP j)
  have h0 : (N : T) * x = P 0 := by
    rw [← hsum, Finset.sum_eq_single 0 hzero (fun h => absurd (Finset.mem_range.2 hN0) h)]
  have hfix : ρ ((N : T) * x) = (N : T) * x := by
    rw [h0, hP 0, pow_zero, map_one, one_mul]
  rw [map_mul, map_natCast] at hfix
  have hNT : (N : T) ≠ 0 := by
    rw [← map_natCast i]; exact (map_ne_zero i).2 hN
  exact hne (mul_left_cancel₀ hNT hfix)

end G
end PadicSections
