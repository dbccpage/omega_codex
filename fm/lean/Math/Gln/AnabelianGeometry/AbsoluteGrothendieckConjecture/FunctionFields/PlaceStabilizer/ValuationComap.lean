import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer.ActionOnUniformizer

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem valuation_eq_one_iff_mem_and_inv_mem₆ {A : Type} [Field A] (W : ValuationSubring A) {z : A} (hz : z ≠ 0) :
    W.valuation z = 1 ↔ z ∈ W ∧ z⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀]
  constructor
  · intro h; rw [h, inv_one]; exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨h1, h2⟩
    have h3 : W.valuation z * (W.valuation z)⁻¹ = 1 :=
      mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hz)
    refine le_antisymm h1 ?_
    calc (1 : W.ValueGroup) = _ := h3.symm
      _ ≤ W.valuation z * 1 := mul_le_mul' le_rfl h2
      _ = _ := mul_one _

theorem comap_valuation_lt_one_iff₆ {A B : Type} [Field A] [Field B] (f : A →+* B) (O : ValuationSubring B) (z : A) :
    (O.comap f).valuation z < 1 ↔ O.valuation (f z) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₂, valuation_lt_one_iff_eq_zero_or_inv_not_mem₂, ValuationSubring.mem_comap, map_inv₀, map_eq_zero_iff f f.injective]

theorem valuation_map_eq_one_of_comap {A B : Type} [Field A] [Field B] (f : A →+* B) (O : ValuationSubring B) {z : A}
    (hz : z ≠ 0) : (O.comap f).valuation z = 1 → O.valuation (f z) = 1 := by
  rw [valuation_eq_one_iff_mem_and_inv_mem₆ _ hz, valuation_eq_one_iff_mem_and_inv_mem₆ _ ((map_ne_zero_iff f f.injective).2 hz),
    ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀]
  exact id

theorem valuation_map_eq_zpow_of_comap {A B : Type} [Field A] [Field B] (f : A →+* B) (O : ValuationSubring B) {x y : A}
    (hy : y ≠ 0) (n : ℤ) (h : (O.comap f).valuation x = (O.comap f).valuation y ^ n) :
    O.valuation (f x) = O.valuation (f y) ^ n := by
  have hvy : (O.comap f).valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hx : x ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; exact zpow_ne_zero n hvy h.symm
  set z := x * (y ^ n)⁻¹
  have hz : z ≠ 0 := mul_ne_zero hx (inv_ne_zero (zpow_ne_zero n hy))
  have h1 : (O.comap f).valuation z = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, h, mul_inv_cancel₀ (zpow_ne_zero n hvy)]
  have h2 := valuation_map_eq_one_of_comap f O hz h1
  have hxz : x = z * y ^ n := by
    simp only [z]; rw [mul_assoc, inv_mul_cancel₀ (zpow_ne_zero n hy), mul_one]
  rw [hxz, map_mul, map_mul, h2, one_mul, map_zpow₀, map_zpow₀]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
