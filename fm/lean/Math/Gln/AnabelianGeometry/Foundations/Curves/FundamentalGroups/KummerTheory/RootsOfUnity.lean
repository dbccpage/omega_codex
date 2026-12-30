import Mathlib

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace ConstantRootsOfUnity

theorem prim (Om : Type) [Field Om] [IsAlgClosed Om] [CharZero Om] (n : ℕ) (hn : 0 < n) :
    ∃ z : Om, IsPrimitiveRoot z n := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : Om) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ (Polynomial.degree_cyclotomic_pos n Om hn).ne'
  exact ⟨z, Polynomial.isRoot_cyclotomic_iff.1 hz⟩

theorem vlt {E : Type} [Field E] (W : ValuationSubring E) (a : E) :
    W.valuation a < 1 ↔ (a = 0 ∨ a⁻¹ ∉ W) := by
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, false_or]
    rw [← W.valuation_le_one_iff, map_inv₀, not_le]
    have h0 : 0 < W.valuation a := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 ha
    exact (one_lt_inv₀ h0).symm

theorem eq_of_pow_eq_pow_linearOrdered {G : Type} [LinearOrderedCommGroupWithZero G] (a b : G) (n : ℕ) (hn : n ≠ 0)
    (h : a ^ n = b ^ n) : a = b :=
  pow_left_injective hn h

theorem valuation_eq_one_of_pow_sub_one_lt_one {E : Type} [Field E] (W : ValuationSubring E) (u : E) (n : ℕ) (hn : n ≠ 0)
    (hu : W.valuation (u ^ n - 1) < 1) : W.valuation u = 1 := by
  have h1 := Valuation.map_one_add_of_lt W.valuation hu
  rw [add_sub_cancel, map_pow] at h1
  exact eq_of_pow_eq_pow_linearOrdered _ _ n hn (by rw [h1, one_pow])

theorem rootConst {Om E : Type} [Field Om] [Field E] [IsAlgClosed Om] [CharZero Om]
    (φ : Om →+* E) (n : ℕ) (hn : 0 < n) (z : E) (hz : z ^ n = 1) : ∃ c : Om, φ c = z := by
  obtain ⟨ξ, hξ⟩ := prim Om n hn
  have : NeZero n := ⟨hn.ne'⟩
  have hξE := hξ.map_of_injective φ.injective
  obtain ⟨i, -, hi⟩ := hξE.eq_pow_of_pow_eq_one hz
  exact ⟨ξ ^ i, by rw [map_pow]; exact hi⟩

end ConstantRootsOfUnity
end K
end PadicSections

end
