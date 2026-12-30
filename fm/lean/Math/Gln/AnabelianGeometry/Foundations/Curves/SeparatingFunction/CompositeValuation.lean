import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Lemmas

noncomputable section

namespace PadicSections
namespace G

namespace GrdNineDComp

variable {L : Type} [Field L]

def comp (W : ValuationSubring L) (R₀ : ValuationSubring (IsLocalRing.ResidueField W)) :
    ValuationSubring L where
  carrier := {f | ∃ h : f ∈ W, IsLocalRing.residue W ⟨f, h⟩ ∈ R₀}
  zero_mem' := ⟨W.zero_mem, by
    have : (⟨0, W.zero_mem⟩ : W) = 0 := rfl
    rw [this, map_zero]; exact R₀.zero_mem⟩
  one_mem' := ⟨W.one_mem, by
    have : (⟨1, W.one_mem⟩ : W) = 1 := rfl
    rw [this, map_one]; exact R₀.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨add_mem ha hb, ?_⟩
    have : (⟨a + b, add_mem ha hb⟩ : W) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, map_add]; exact add_mem ha' hb'
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    have : (⟨a * b, mul_mem ha hb⟩ : W) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, map_mul]; exact mul_mem ha' hb'
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨neg_mem ha, ?_⟩
    have : (⟨-a, neg_mem ha⟩ : W) = -⟨a, ha⟩ := rfl
    rw [this, map_neg]; exact neg_mem ha'
  mem_or_inv_mem' := by
    intro f
    by_cases hf : f ∈ W
    · by_cases hm : W.valuation f < 1
      · left
        refine ⟨hf, ?_⟩
        have : IsLocalRing.residue W ⟨f, hf⟩ = 0 := by
          rw [IsLocalRing.residue_eq_zero_iff, W.valuation_lt_one_iff]; exact hm
        rw [this]; exact R₀.zero_mem
      · have h1 : W.valuation f = 1 :=
          le_antisymm ((W.valuation_le_one_iff f).2 hf) (not_lt.1 hm)
        have hf0 : f ≠ 0 := by rintro rfl; simp at h1
        have hfi : f⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one])
        have hprod : (⟨f, hf⟩ : W) * ⟨f⁻¹, hfi⟩ = 1 := Subtype.ext (by simp [hf0])
        have hr : IsLocalRing.residue W ⟨f⁻¹, hfi⟩ = (IsLocalRing.residue W ⟨f, hf⟩)⁻¹ := by
          refine eq_inv_of_mul_eq_one_right ?_
          rw [← map_mul, hprod, map_one]
        rcases R₀.mem_or_inv_mem (IsLocalRing.residue W ⟨f, hf⟩) with h | h
        · exact Or.inl ⟨hf, h⟩
        · exact Or.inr ⟨hfi, by rw [hr]; exact h⟩
    · right
      have hfi : f⁻¹ ∈ W := (W.mem_or_inv_mem f).resolve_left hf
      refine ⟨hfi, ?_⟩
      have hlt : W.valuation f⁻¹ < 1 := by
        refine GrdNineDGlue.lt_of_inv_not_mem ?_
        rwa [inv_inv]
      have : IsLocalRing.residue W ⟨f⁻¹, hfi⟩ = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, W.valuation_lt_one_iff]; exact hlt
      rw [this]; exact R₀.zero_mem

theorem comp_le (W : ValuationSubring L) (R₀ : ValuationSubring (IsLocalRing.ResidueField W)) :
    comp W R₀ ≤ W := fun _ ⟨h, _⟩ => h

theorem mem_comp {W : ValuationSubring L} {R₀ : ValuationSubring (IsLocalRing.ResidueField W)}
    {f : L} : f ∈ comp W R₀ ↔ ∃ h : f ∈ W, IsLocalRing.residue W ⟨f, h⟩ ∈ R₀ := Iff.rfl

end GrdNineDComp

end G
end PadicSections
