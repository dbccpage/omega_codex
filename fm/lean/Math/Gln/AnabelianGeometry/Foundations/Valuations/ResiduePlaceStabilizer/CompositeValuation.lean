import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace CompositeValuationSubring₂

variable {K F : Type} [Field K] [Field F]

theorem res_zero (W : ValuationSubring K) {x : K} (hx : x ∈ W) (hxi : x⁻¹ ∉ W) :
    IsLocalRing.residue W ⟨x, hx⟩ = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  apply hxi
  have e : x * (((u⁻¹ : Wˣ) : W) : K) = 1 := by
    have h1 := congrArg Subtype.val u.mul_inv
    rw [hu] at h1
    simpa using h1
  rw [inv_eq_of_mul_eq_one_right e]
  exact ((u⁻¹ : Wˣ) : W).2

def comp (W : ValuationSubring K) (j : IsLocalRing.ResidueField W →+* F) (y : ValuationSubring F) :
    ValuationSubring K where
  carrier := {x | ∃ h : x ∈ W, j (IsLocalRing.residue W ⟨x, h⟩) ∈ y}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    have e : (⟨a * b, mul_mem ha hb⟩ : W) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [e, map_mul, map_mul]
    exact mul_mem ha' hb'
  one_mem' := ⟨W.one_mem, by
    have e : (⟨1, W.one_mem⟩ : W) = 1 := rfl
    rw [e, map_one, map_one]
    exact y.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨add_mem ha hb, ?_⟩
    have e : (⟨a + b, add_mem ha hb⟩ : W) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [e, map_add, map_add]
    exact add_mem ha' hb'
  zero_mem' := ⟨W.zero_mem, by
    have e : (⟨0, W.zero_mem⟩ : W) = 0 := rfl
    rw [e, map_zero, map_zero]
    exact y.zero_mem⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨neg_mem ha, ?_⟩
    have e : (⟨-a, neg_mem ha⟩ : W) = -⟨a, ha⟩ := rfl
    rw [e, map_neg, map_neg]
    exact neg_mem ha'
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x ∈ W
    · by_cases hxi : x⁻¹ ∈ W
      · by_cases h0 : x = 0
        · left
          refine ⟨hx, ?_⟩
          have e : (⟨x, hx⟩ : W) = 0 := Subtype.ext h0
          rw [e, map_zero, map_zero]
          exact y.zero_mem
        · have hm : j (IsLocalRing.residue W ⟨x, hx⟩) * j (IsLocalRing.residue W ⟨x⁻¹, hxi⟩) = 1 := by
            rw [← map_mul, ← map_mul]
            have e : (⟨x, hx⟩ : W) * ⟨x⁻¹, hxi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
            rw [e, map_one, map_one]
          rcases y.mem_or_inv_mem (j (IsLocalRing.residue W ⟨x, hx⟩)) with h | h
          · exact Or.inl ⟨hx, h⟩
          · right
            refine ⟨hxi, ?_⟩
            rw [← inv_eq_of_mul_eq_one_right hm]
            exact h
      · left
        refine ⟨hx, ?_⟩
        rw [res_zero W hx hxi, map_zero]
        exact y.zero_mem
    · have hxi : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hx
      right
      refine ⟨hxi, ?_⟩
      rw [res_zero W hxi (by rw [inv_inv]; exact hx), map_zero]
      exact y.zero_mem

theorem mem_comp (W : ValuationSubring K) (j : IsLocalRing.ResidueField W →+* F) (y : ValuationSubring F)
    (x : K) : x ∈ comp W j y ↔ ∃ h : x ∈ W, j (IsLocalRing.residue W ⟨x, h⟩) ∈ y := Iff.rfl

end CompositeValuationSubring₂
end G
end PadicSections
