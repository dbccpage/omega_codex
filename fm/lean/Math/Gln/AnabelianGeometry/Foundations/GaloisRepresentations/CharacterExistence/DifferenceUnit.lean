import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

noncomputable section

namespace PadicSections
namespace G
namespace FiniteConstantPowers

theorem pow_iter {R : Type} [Monoid R] {p a : ℕ} {x : R} (h : x ^ (p ^ a) = x) (k : ℕ) :
    x ^ (p ^ (a * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem common {R : Type} [Monoid R] {p : ℕ} {x y : R}
    (hx : ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) (hy : ∃ n : ℕ, 1 ≤ n ∧ y ^ (p ^ n) = y) :
    ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x ∧ y ^ (p ^ n) = y := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
    pow_iter hxa b, ?_⟩
  rw [mul_comm]; exact pow_iter hyb a

theorem unit_of {F : Type} [Field F] {q : ℕ} (hq : 2 ≤ q) {x : F} (hx : x ^ q = x) (h0 : x ≠ 0) :
    x ^ (q - 1) = 1 := by
  have : x * x ^ (q - 1) = x * 1 := by
    rw [mul_one, ← pow_succ']; rw [show q - 1 + 1 = q by omega]; exact hx
  exact mul_left_cancel₀ h0 this

theorem key {F : Type} [Field F] (S : Subring F) {q : ℕ} (hq : 2 ≤ q) {x y : F}
    (hxS : x ∈ S) (hyS : y ∈ S) (hx : x ^ q = x) (hy : y ^ q = y) (hxy : x ≠ y) :
    ∃ w ∈ S, (x - y) * w = (q : F) - 1 := by
  by_cases h0 : x = 0
  · subst h0
    have hy0 : y ≠ 0 := fun h => hxy h.symm
    have hu := unit_of hq hy hy0
    refine ⟨-(((q : F) - 1) * y ^ (q - 2)), ?_, ?_⟩
    · apply S.neg_mem; apply S.mul_mem
      · apply S.sub_mem ((natCast_mem S q)) S.one_mem
      · exact S.pow_mem hyS _
    · have : y * y ^ (q - 2) = 1 := by
        rw [← pow_succ']; rw [show q - 2 + 1 = q - 1 by omega]; exact hu
      linear_combination ((q : F) - 1) * this
  by_cases h1 : y = 0
  · subst h1
    have hu := unit_of hq hx h0
    refine ⟨((q : F) - 1) * x ^ (q - 2), ?_, ?_⟩
    · apply S.mul_mem
      · apply S.sub_mem ((natCast_mem S q)) S.one_mem
      · exact S.pow_mem hxS _
    · have : x * x ^ (q - 2) = 1 := by
        rw [← pow_succ']; rw [show q - 2 + 1 = q - 1 by omega]; exact hu
      linear_combination ((q : F) - 1) * this
  have hux := unit_of hq hx h0
  have huy := unit_of hq hy h1
  have hxx : x * x ^ (q - 2) = 1 := by
    rw [← pow_succ']; rw [show q - 2 + 1 = q - 1 by omega]; exact hux
  set z := y * x ^ (q - 2) with hz
  have hzq : z ^ (q - 1) = 1 := by
    rw [hz, mul_pow, huy, one_mul, ← pow_mul]
    rw [show (q - 2) * (q - 1) = (q - 1) * (q - 2) by ring, pow_mul, hux, one_pow]
  have hxz : x * z = y := by
    rw [hz, mul_comm y, ← mul_assoc, hxx, one_mul]
  have hz1 : z ≠ 1 := by
    intro h; apply hxy; rw [← hxz, h, mul_one]
  have hsum : ∑ j ∈ Finset.range (q - 1), z ^ j = 0 := by
    have := mul_neg_geom_sum z (q - 1)
    rw [hzq, sub_self] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h).symm hz1
    · exact h
  set w0 := ∑ j ∈ Finset.range (q - 1), ∑ k ∈ Finset.range j, z ^ k with hw0
  have hw : (1 - z) * w0 = (q : F) - 1 := by
    rw [hw0, Finset.mul_sum]
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib, hsum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sub_zero]
    rw [Nat.cast_sub (by omega)]; simp
  have hzS : z ∈ S := S.mul_mem hyS (S.pow_mem hxS _)
  refine ⟨x ^ (q - 2) * w0, S.mul_mem (S.pow_mem hxS _) ?_, ?_⟩
  · rw [hw0]
    exact S.sum_mem fun j _ => S.sum_mem fun k _ => S.pow_mem hzS _
  · have e : x - y = x * (1 - z) := by rw [mul_sub, mul_one, hxz]
    rw [e]
    calc x * (1 - z) * (x ^ (q - 2) * w0) = (x * x ^ (q - 2)) * ((1 - z) * w0) := by ring
      _ = (q : F) - 1 := by rw [hxx, hw, one_mul]

end FiniteConstantPowers
end G
end PadicSections
