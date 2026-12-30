import Mathlib
namespace ArtinSoluble.Aux
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

theorem geom_sum_prime_pow (h2 : p ≠ 2) {a : ℤ} (ha : (p : ℤ) ∣ a - 1) (j : ℕ) :
    ∃ y, ∑ i ∈ range (p ^ j), a ^ i = p ^ j * (1 + p * y) := by
  by_cases h1 : a = 1
  · exact ⟨0, by simp [h1]⟩
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq hp.out ha
    ((mul_dvd_mul (mul_dvd_mul_right ha _) ha).trans (by
      rw [← pow_three']; exact pow_dvd_pow _ (by have := hp.out.two_le; omega))) 1 j
  refine ⟨y, mul_right_cancel₀ (sub_ne_zero.2 h1) ?_⟩
  rw [geom_sum_mul]
  linear_combination hy

theorem dvd_of_norm (h2 : p ≠ 2) {n : ℕ} (a x : ZMod (p ^ n))
    (h : ∀ k, a ^ k = 1 → (∑ i ∈ range k, a ^ i) * x = 0) : a - 1 ∣ x := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  have hz : (p : ZMod (p ^ n)) ^ n = 0 := by exact_mod_cast ZMod.natCast_self _
  suffices hd : (Int.gcd (a - 1) (p ^ n : ℕ) : ℤ) ∣ x by
    obtain ⟨t, rfl⟩ := hd
    rw [Int.gcd_eq_gcd_ab]
    push_cast
    rw [hz, zero_mul, add_zero, mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨e, he, hg⟩ := (Nat.dvd_prime_pow hp.out).1
    (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right (a - 1) (p ^ n : ℕ)))
  have ha := Int.gcd_dvd_left (a - 1) (p ^ n : ℕ)
  rw [hg, Nat.cast_pow] at ha ⊢
  rcases eq_or_ne e 0 with rfl | h0
  · simp
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨y, hy⟩ := geom_sum_prime_pow h2 ((dvd_pow_self _ h0).trans ha) j
  obtain ⟨b, hb⟩ := ha
  have hy' := congrArg (Int.cast (R := ZMod (p ^ (e + j)))) hy
  have hb' := congrArg (Int.cast (R := ZMod (p ^ (e + j)))) hb
  push_cast at hy' hb'
  have h1 := h (p ^ j) (by
    rw [← sub_eq_zero, ← geom_sum_mul, hy', hb']; linear_combination (1 + p * y) * b * hz)
  have hu : IsUnit (1 + p * y : ZMod (p ^ (e + j))) :=
    IsNilpotent.isUnit_one_add ⟨e + j, by rw [mul_pow, hz, zero_mul]⟩
  have h3 : ((x * p ^ j : ℤ) : ZMod (p ^ (e + j))) = 0 := hu.mul_right_eq_zero.1 (by
    rw [← h1, hy']; push_cast; ring)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, pow_add] at h3
  exact (mul_dvd_mul_iff_right (by simp [hp.out.ne_zero])).1 h3

theorem coboundary_of_vanish (h2 : p ≠ 2) {n : ℕ} {G : Type} [Group G] (χ : G →* ZMod (p ^ n))
    {h : G → ZMod (p ^ n)} (hh : ∀ a b, h (a * b) = h a + χ a * h b) (h0 : ∀ g, χ g = 1 → h g = 0) :
    ∃ m, ∀ g, h g = χ g * m - m := by
  have := ZMod.isCyclic_units_of_prime_pow p hp.out h2 n
  obtain ⟨⟨_, z, rfl⟩, hz⟩ := IsCyclic.exists_monoid_generator (α := χ.toHomUnits.range)
  have hk (k : ℕ) : h (z ^ k) = (∑ i ∈ range k, χ z ^ i) * h z := by
    induction k with
    | zero => simpa using h0 1
    | succ k ih => rw [pow_succ, hh, ih, sum_range_succ, map_pow, add_mul]
  obtain ⟨m, hm⟩ := dvd_of_norm h2 (χ z) (h z) fun k e => hk k ▸ h0 _ (by rwa [map_pow])
  refine ⟨m, fun g => ?_⟩
  obtain ⟨k, e⟩ := hz ⟨_, g, rfl⟩
  replace e : χ z ^ k = χ g := congr(($e).1.1)
  have := hh (z ^ k) ((z ^ k)⁻¹ * g)
  rw [mul_inv_cancel_left, h0 (_ * g) (by rw [map_mul, ← e, ← map_pow, ← map_mul, inv_mul_cancel, map_one]),
    hk, hm, ← mul_assoc, geom_sum_mul, e] at this
  rw [this]; ring

end ArtinSoluble.Aux
