import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem valuation_lt_one_iff_eq_zero_or_inv_not_mem₉ {F : Type} [Field F] (A : ValuationSubring F) (x : F) :
    A.valuation x < 1 ↔ (x = 0 ∨ x⁻¹ ∉ A) := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp only [hx, false_or]
    rw [← A.valuation_le_one_iff, map_inv₀, not_le]
    have h0 : 0 < A.valuation x := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx
    exact (one_lt_inv₀ h0).symm

theorem residueHom_mul_residueHom_inv {F E : Type} [Field F] [Field E] (W₁ : ValuationSubring F)
    (r₁ : W₁ →+* E) (x : F) (hx0 : x ≠ 0) (hx : x ∈ W₁) (hxi : x⁻¹ ∈ W₁) :
    r₁ ⟨x, hx⟩ * r₁ ⟨x⁻¹, hxi⟩ = 1 := by
  rw [← map_mul]
  have : (⟨x, hx⟩ * ⟨x⁻¹, hxi⟩ : W₁) = 1 := Subtype.ext (by simp [hx0])
  rw [this, map_one]

def CompositeValuationRing {F E : Type} [Field F] [Field E] (W₁ : ValuationSubring F)
    (r₁ : W₁ →+* E) (hk : ∀ a : W₁, r₁ a = 0 ↔ W₁.valuation (a : F) < 1)
    (w' : ValuationSubring E) : ValuationSubring F where
  carrier := {x | ∃ h : x ∈ W₁, r₁ ⟨x, h⟩ ∈ w'}
  zero_mem' := ⟨W₁.zero_mem, by
    have : (⟨0, W₁.zero_mem⟩ : W₁) = 0 := rfl
    rw [this, map_zero]; exact w'.zero_mem⟩
  one_mem' := ⟨W₁.one_mem, by
    have : (⟨1, W₁.one_mem⟩ : W₁) = 1 := rfl
    rw [this, map_one]; exact w'.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨W₁.add_mem _ _ ha hb, ?_⟩
    have : (⟨a + b, W₁.add_mem _ _ ha hb⟩ : W₁) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add]; exact w'.add_mem _ _ ha' hb'
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨W₁.mul_mem _ _ ha hb, ?_⟩
    have : (⟨a * b, W₁.mul_mem _ _ ha hb⟩ : W₁) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, map_mul]; exact w'.mul_mem _ _ ha' hb'
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨W₁.neg_mem _ ha, ?_⟩
    have : (⟨-a, W₁.neg_mem _ ha⟩ : W₁) = -⟨a, ha⟩ := rfl
    rw [this, map_neg]; exact w'.neg_mem _ ha'
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x ∈ W₁
    · by_cases hu : r₁ ⟨x, hx⟩ = 0
      · left; exact ⟨hx, by rw [hu]; exact w'.zero_mem⟩
      · have hv : ¬ W₁.valuation x < 1 := fun h => hu ((hk _).2 h)
        rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₉, not_or, not_not] at hv
        obtain ⟨hx0, hxi⟩ := hv
        have hprod := residueHom_mul_residueHom_inv W₁ r₁ x hx0 hx hxi
        rcases w'.mem_or_inv_mem (r₁ ⟨x, hx⟩) with h | h
        · left; exact ⟨hx, h⟩
        · right; refine ⟨hxi, ?_⟩
          rw [eq_inv_of_mul_eq_one_right hprod]; exact h
    · right
      have hxi : x⁻¹ ∈ W₁ := (W₁.mem_or_inv_mem x).resolve_left hx
      refine ⟨hxi, ?_⟩
      have h0 : r₁ ⟨x⁻¹, hxi⟩ = 0 := (hk _).2 (by
        show W₁.valuation x⁻¹ < 1
        rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₉, inv_inv]; exact Or.inr hx)
      rw [h0]; exact w'.zero_mem

end G
end PadicSections

namespace PadicSections
namespace G

section
variable {F E : Type} [Field F] [Field E] (W₁ : ValuationSubring F)
    (r₁ : W₁ →+* E) (hk : ∀ a : W₁, r₁ a = 0 ↔ W₁.valuation (a : F) < 1)
    (w' : ValuationSubring E)

theorem compositeValuationRing_le : CompositeValuationRing W₁ r₁ hk w' ≤ W₁ :=
  fun _ ⟨h, _⟩ => h

theorem mem_compositeValuationRing_iff (x : F) (h : x ∈ W₁) :
    x ∈ CompositeValuationRing W₁ r₁ hk w' ↔ r₁ ⟨x, h⟩ ∈ w' :=
  ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨h, h'⟩⟩

theorem residue_mem_of_mem_compositeValuationRing (a : CompositeValuationRing W₁ r₁ hk w') :
    r₁ ⟨a, compositeValuationRing_le W₁ r₁ hk w' a.2⟩ ∈ w' := by
  obtain ⟨h, h'⟩ := a.2; exact h'

theorem compositeValuationRing_valuation_lt_one_iff (a : CompositeValuationRing W₁ r₁ hk w') :
    (CompositeValuationRing W₁ r₁ hk w').valuation (a : F) < 1 ↔
      w'.valuation (r₁ ⟨a, compositeValuationRing_le W₁ r₁ hk w' a.2⟩) < 1 := by
  obtain ⟨x, hx, hx'⟩ := a
  show _ < 1 ↔ w'.valuation (r₁ ⟨x, hx⟩) < 1
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₉, valuation_lt_one_iff_eq_zero_or_inv_not_mem₉]
  by_cases hx0 : x = 0
  · subst hx0
    have : (⟨0, hx⟩ : W₁) = 0 := rfl
    simp [this]
  simp only [hx0, false_or]
  by_cases hu : r₁ ⟨x, hx⟩ = 0
  · simp only [hu, true_or, iff_true]
    rintro ⟨hxi, _⟩
    have := residueHom_mul_residueHom_inv W₁ r₁ x hx0 hx hxi
    rw [hu, zero_mul] at this; exact zero_ne_one this
  simp only [hu, false_or]
  have hv : ¬ W₁.valuation x < 1 := fun h => hu ((hk _).2 h)
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₉, not_or, not_not] at hv
  obtain ⟨_, hxi⟩ := hv
  have hprod := residueHom_mul_residueHom_inv W₁ r₁ x hx0 hx hxi
  rw [mem_compositeValuationRing_iff W₁ r₁ hk w' _ hxi, eq_inv_of_mul_eq_one_right hprod]

end

end G
end PadicSections
