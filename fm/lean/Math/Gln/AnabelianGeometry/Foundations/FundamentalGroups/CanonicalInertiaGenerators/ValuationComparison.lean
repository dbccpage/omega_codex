import Mathlib

namespace PadicSections
namespace G
namespace ValuationSubringComparison

theorem vle {F : Type} [Field F] (A : ValuationSubring F) (a b : F) :
    A.valuation a ≤ A.valuation b ↔ (b = 0 → a = 0) ∧ (b ≠ 0 → a / b ∈ A) := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, Valuation.zero_iff, ne_eq, not_true_eq_false,
      IsEmpty.forall_iff, and_true, forall_const]
  · have hv : A.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
    rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hv)]
    simp [hb]

theorem tr {F F' : Type} [Field F] [Field F'] (A : ValuationSubring F') (f : F →+* F') (a b : F) :
    (A.comap f).valuation a ≤ (A.comap f).valuation b ↔ A.valuation (f a) ≤ A.valuation (f b) := by
  rw [vle, vle, ValuationSubring.mem_comap, map_div₀]
  simp only [ne_eq, map_eq_zero]

theorem valuation_comap_lt_one_iff₂₀ {F F' : Type} [Field F] [Field F'] (A : ValuationSubring F') (f : F →+* F') (a : F) :
    (A.comap f).valuation a < 1 ↔ A.valuation (f a) < 1 := by
  have h := tr A f 1 a
  rw [map_one, map_one, map_one] at h
  rw [← not_le, ← not_le, h]

theorem valuation_comap_eq_one_iff₆ {F F' : Type} [Field F] [Field F'] (A : ValuationSubring F') (f : F →+* F') (a : F) :
    (A.comap f).valuation a = 1 ↔ A.valuation (f a) = 1 := by
  have h1 := tr A f 1 a
  have h2 := tr A f a 1
  rw [map_one, map_one, map_one] at h1 h2
  rw [le_antisymm_iff, le_antisymm_iff, h1, h2]

theorem mul_near {F : Type} [Field F] (A : ValuationSubring F) {a b c d : F}
    (ha : A.valuation (a - c) < 1) (hb : A.valuation (b - d) < 1) (hc : c ∈ A) (hd : d ∈ A) :
    A.valuation (a * b - c * d) < 1 := by
  have ha' : A.valuation a ≤ 1 := by
    have : a = (a - c) + c := by ring
    rw [this]
    exact le_trans (Valuation.map_add _ _ _) (max_le ha.le ((A.valuation_le_one_iff _).2 hc))
  have hd' : A.valuation d ≤ 1 := (A.valuation_le_one_iff _).2 hd
  have e : a * b - c * d = a * (b - d) + (a - c) * d := by ring
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul]
    calc A.valuation a * A.valuation (b - d) ≤ 1 * A.valuation (b - d) :=
          mul_le_mul' ha' le_rfl
      _ < 1 := by rw [one_mul]; exact hb
  · rw [map_mul]
    calc A.valuation (a - c) * A.valuation d ≤ A.valuation (a - c) * 1 :=
          mul_le_mul' le_rfl hd'
      _ < 1 := by rw [mul_one]; exact ha

end ValuationSubringComparison
end G
end PadicSections
