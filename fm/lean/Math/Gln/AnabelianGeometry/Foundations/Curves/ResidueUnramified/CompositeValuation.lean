import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace CompositeValuationViaResidue

variable {K F : Type} [Field K] [Field F]

theorem inv_of_res (W : ValuationSubring K) (z : W) (hz : IsLocalRing.residue W z ≠ 0) :
    ∃ w : W, (w : K) = (z : K)⁻¹ ∧ IsLocalRing.residue W w = (IsLocalRing.residue W z)⁻¹ := by
  have hu : IsUnit z := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    exact hz
  obtain ⟨v, rfl⟩ := hu
  have h1 : ((v⁻¹ : Wˣ) : W) * (v : W) = 1 := v.inv_mul
  refine ⟨((v⁻¹ : Wˣ) : W), ?_, ?_⟩
  · have := congrArg (fun t : W => (t : K)) h1
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
    exact eq_inv_of_mul_eq_one_left this
  · have h3 : IsLocalRing.residue W ((v⁻¹ : Wˣ) : W) * IsLocalRing.residue W (v : W) = 1 := by
      rw [← map_mul, h1, map_one]
    exact eq_inv_of_mul_eq_one_left h3

def comp (W : ValuationSubring K) (f : IsLocalRing.ResidueField W →+* F) (y : ValuationSubring F) :
    ValuationSubring K where
  carrier := {x | ∃ h : x ∈ W, f (IsLocalRing.residue W ⟨x, h⟩) ∈ y}
  mul_mem' := by
    rintro a b ⟨ha, hya⟩ ⟨hb, hyb⟩
    refine ⟨mul_mem ha hb, ?_⟩
    have e : (⟨a * b, mul_mem ha hb⟩ : W) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [e, map_mul, map_mul]
    exact mul_mem hya hyb
  one_mem' := ⟨W.one_mem, by
    have e : (⟨1, W.one_mem⟩ : W) = 1 := rfl
    rw [e, map_one, map_one]
    exact y.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, hya⟩ ⟨hb, hyb⟩
    refine ⟨add_mem ha hb, ?_⟩
    have e : (⟨a + b, add_mem ha hb⟩ : W) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [e, map_add, map_add]
    exact add_mem hya hyb
  zero_mem' := ⟨W.zero_mem, by
    have e : (⟨0, W.zero_mem⟩ : W) = 0 := rfl
    rw [e, map_zero, map_zero]
    exact y.zero_mem⟩
  neg_mem' := by
    rintro a ⟨ha, hya⟩
    refine ⟨neg_mem ha, ?_⟩
    have e : (⟨-a, neg_mem ha⟩ : W) = -⟨a, ha⟩ := rfl
    rw [e, map_neg, map_neg]
    exact neg_mem hya
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x ∈ W
    · by_cases hr : IsLocalRing.residue W ⟨x, hx⟩ = 0
      · left
        exact ⟨hx, by rw [hr, map_zero]; exact y.zero_mem⟩
      · rcases y.mem_or_inv_mem (f (IsLocalRing.residue W ⟨x, hx⟩)) with h | h
        · left
          exact ⟨hx, h⟩
        · right
          obtain ⟨w, hw, hwr⟩ := inv_of_res W ⟨x, hx⟩ hr
          have hw' : (w : K) = x⁻¹ := hw
          refine ⟨hw' ▸ w.2, ?_⟩
          have e : (⟨x⁻¹, hw' ▸ w.2⟩ : W) = w := Subtype.ext hw'.symm
          rw [e, hwr, map_inv₀]
          exact h
    · right
      have hi : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hx
      refine ⟨hi, ?_⟩
      by_cases hr : IsLocalRing.residue W ⟨x⁻¹, hi⟩ = 0
      · rw [hr, map_zero]
        exact y.zero_mem
      · exfalso
        obtain ⟨w, hw, -⟩ := inv_of_res W ⟨x⁻¹, hi⟩ hr
        apply hx
        have : (w : K) = x := by rw [hw]; exact inv_inv x
        exact this ▸ w.2

theorem mem_comp (W : ValuationSubring K) (f : IsLocalRing.ResidueField W →+* F) (y : ValuationSubring F)
    (x : K) : x ∈ comp W f y ↔ ∃ h : x ∈ W, f (IsLocalRing.residue W ⟨x, h⟩) ∈ y := Iff.rfl

end CompositeValuationViaResidue
end G
end PadicSections
