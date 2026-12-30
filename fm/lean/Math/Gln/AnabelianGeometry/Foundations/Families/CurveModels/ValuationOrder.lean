import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ValuationOrderComparison

variable {K : Type} [Field K] (V : ValuationSubring K)

def HasValuationSubringOrder (Y : K) (e : ℤ) : Prop :=
  ∃ t : K, V.valuation t < 1 ∧ (∀ y : K, V.valuation y < 1 → V.valuation y ≤ V.valuation t) ∧
    V.valuation Y = V.valuation t ^ e

theorem lt_one_iff (a : K) : V.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ V := by
  by_cases ha : a = 0
  · subst ha; simp
  · have h1 : V.valuation a ≠ 0 := by simpa using ha
    rw [← V.valuation_le_one_iff, map_inv₀]
    simp only [ha, false_or, not_le]
    constructor
    · intro h; exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h1, h⟩
    · intro h; exact (one_lt_inv_iff₀.1 h).2

theorem le_iff (a b : K) : V.valuation a ≤ V.valuation b ↔ a = 0 ∨ (b ≠ 0 ∧ a * b⁻¹ ∈ V) := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp [ha]
  have hb1 : V.valuation b ≠ 0 := by simpa using hb
  simp only [ha, hb, false_or, ne_eq, not_false_eq_true, true_and]
  rw [← V.valuation_le_one_iff, map_mul, map_inv₀]
  constructor
  · intro h
    calc V.valuation a * (V.valuation b)⁻¹ ≤ V.valuation b * (V.valuation b)⁻¹ :=
          mul_le_mul_left h _
      _ = 1 := mul_inv_cancel₀ hb1
  · intro h
    calc V.valuation a = V.valuation a * (V.valuation b)⁻¹ * V.valuation b := by
          rw [mul_assoc, inv_mul_cancel₀ hb1, mul_one]
      _ ≤ 1 * V.valuation b := mul_le_mul_left h _
      _ = V.valuation b := one_mul _

def ValuationEqByMembership (a b : K) : Prop :=
  (a = 0 ∨ (b ≠ 0 ∧ a * b⁻¹ ∈ V)) ∧ (b = 0 ∨ (a ≠ 0 ∧ b * a⁻¹ ∈ V))

theorem eq_iff (a b : K) : V.valuation a = V.valuation b ↔ ValuationEqByMembership V a b := by
  rw [le_antisymm_iff, le_iff, le_iff]; rfl

theorem hasValuationSubringOrder_iff {t : K} (ht1 : V.valuation t < 1)
    (ht2 : ∀ y : K, V.valuation y < 1 → V.valuation y ≤ V.valuation t) (Y : K) (e : ℤ) :
    HasValuationSubringOrder V Y e ↔ ValuationEqByMembership V Y (t ^ e) := by
  rw [← eq_iff, map_zpow₀]
  constructor
  · rintro ⟨t', h1, h2, h3⟩
    rw [h3, le_antisymm (h2 t ht1) (ht2 t' h1)]
  · intro h; exact ⟨t, ht1, ht2, h⟩

end ValuationOrderComparison
end G
end PadicSections
