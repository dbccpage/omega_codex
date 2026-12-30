import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.FieldStatements

namespace PadicSections
namespace G
namespace ClosureValuationMaximalIdeal

variable {E : Type} [Field E]

theorem lt_one_iff (V : ValuationSubring (HE.Cl E)) (x : HE.Cl E) :
    V.valuation x < 1 ↔ x ∈ V ∧ (x ≠ 0 → x⁻¹ ∉ V) := by
  constructor
  · intro h
    refine ⟨(V.valuation_le_one_iff x).1 h.le, fun hx hxi => ?_⟩
    have h1 : V.valuation x * V.valuation x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    have h2 := (V.valuation_le_one_iff _).2 hxi
    have : V.valuation x * V.valuation x⁻¹ < 1 :=
      mul_lt_one_of_lt_of_le h h2
    rw [h1] at this
    exact lt_irrefl _ this
  · rintro ⟨hx, hxi⟩
    have hle := (V.valuation_le_one_iff x).2 hx
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
      apply hxi hx0
      rw [← V.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem keeps_lt {y : HE.GK E} {V : ValuationSubring (HE.Cl E)} (hy : HE.CKeeps y V)
    (b : HE.Cl E) : V.valuation (y b) < 1 ↔ V.valuation b < 1 := by
  rw [lt_one_iff, lt_one_iff, hy b, ← map_inv₀, hy b⁻¹]
  simp only [ne_eq, map_eq_zero]

theorem act_lt (h : HE.GK E) (W : ValuationSubring (HE.Cl E)) (x : HE.Cl E) :
    (HE.act h W).valuation x < 1 ↔ W.valuation (h⁻¹ x) < 1 := by
  rw [lt_one_iff, lt_one_iff]
  have e : ∀ z, z ∈ HE.act h W ↔ h⁻¹ z ∈ W := fun z => Iff.rfl
  rw [e, e, ← map_inv₀]
  simp only [ne_eq, map_eq_zero]

theorem exists_close (V : ValuationSubring (HE.Cl E)) {r : ℕ} (hr : 0 < r) {ζ : HE.Cl E}
    (hζ : IsPrimitiveRoot ζ r) (a b : HE.Cl E) (h : V.valuation (a ^ r - b ^ r) < 1) :
    ∃ z : HE.Cl E, z ^ r = 1 ∧ V.valuation (a - z * b) < 1 := by
  have e := hζ.pow_sub_pow_eq_prod_sub_mul (x := a) (y := b) hr
  rw [e, map_prod] at h
  by_contra hne
  push Not at hne
  have : 1 ≤ ∏ z ∈ Polynomial.nthRootsFinset r (1 : HE.Cl E), V.valuation (a - z * b) :=
    Finset.one_le_prod' fun z hz => hne z ((Polynomial.mem_nthRootsFinset hr _).1 hz)
  exact absurd h (not_lt.2 this)

end ClosureValuationMaximalIdeal
end G
end PadicSections
