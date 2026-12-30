import Mathlib

noncomputable section

namespace PadicSections.G.NilpotentOfTracePowersZero

open Polynomial

theorem isNilpotent_of_trace_pow_eq_zero₄ {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : Module.End K V)
    (h : ∀ k, 1 ≤ k → LinearMap.trace K V (f ^ k) = 0) : IsNilpotent f := by
  classical
  have hm0 : minpoly K f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral f)
  obtain ⟨g, hmg, hg⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly K f) hm0 0
  simp only [map_zero, sub_zero] at hmg hg
  obtain ⟨a, ha⟩ : ∃ a, a = (minpoly K f).rootMultiplicity 0 := ⟨_, rfl⟩
  rw [← ha] at hmg
  have hcop : IsCoprime ((X : K[X]) ^ (a + 1)) g :=
    ((irreducible_X).coprime_iff_not_dvd.mpr hg).pow_left
  obtain ⟨s, t, hst⟩ := hcop
  have hm : aeval f (X ^ (a + 1) * g) = 0 := by
    have hd : minpoly K f ∣ X ^ (a + 1) * g := by
      rw [hmg]; exact mul_dvd_mul_right (pow_dvd_pow X (Nat.le_succ a)) g
    obtain ⟨r, hr⟩ := hd
    rw [hr, map_mul, minpoly.aeval, zero_mul]
  obtain ⟨P, hP⟩ : ∃ P, P = aeval f (s * X ^ (a + 1)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = aeval f (t * g) := ⟨_, rfl⟩
  have hPQ : P + Q = 1 := by rw [hP, hQ, ← map_add, hst, map_one]
  have hPQ0 : P * Q = 0 := by
    rw [hP, hQ, ← map_mul,
      show s * X ^ (a + 1) * (t * g) = s * t * (X ^ (a + 1) * g) by ring, map_mul, hm, mul_zero]
  have hidem : IsIdempotentElem P := by
    unfold IsIdempotentElem
    calc P * P = P * (P + Q) - P * Q := by rw [mul_add]; abel
      _ = P := by rw [hPQ, mul_one, hPQ0, sub_zero]
  have htr : LinearMap.trace K V P = 0 := by
    rw [hP, aeval_eq_sum_range, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      simp [coeff_mul_X_pow']
    · rw [h i hi, smul_zero]
  have hP0 : P = 0 := (LinearMap.IsIdempotentElem.trace_eq_zero_iff (e := P) hidem).mp htr
  have hQ1 : Q = 1 := by rw [← hPQ, hP0, zero_add]
  refine ⟨a + 1, ?_⟩
  calc f ^ (a + 1) = f ^ (a + 1) * Q := by rw [hQ1, mul_one]
    _ = aeval f (X ^ (a + 1) * (t * g)) := by rw [hQ]; simp only [map_mul, map_pow, aeval_X]
    _ = aeval f (t * (X ^ (a + 1) * g)) := by congr 1; ring
    _ = 0 := by rw [map_mul, hm, mul_zero]

end PadicSections.G.NilpotentOfTracePowersZero
