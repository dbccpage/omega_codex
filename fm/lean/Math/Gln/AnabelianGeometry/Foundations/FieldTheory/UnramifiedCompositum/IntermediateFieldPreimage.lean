import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace IntermediateFieldPreimage

theorem val_lt_one_iff {K : Type*} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h0 : A.valuation x ≠ 0 := by simpa using hx
    rw [← A.valuation_le_one_iff, map_inv₀]
    constructor
    · intro h; right; intro h2
      have := (inv_le_one₀ (zero_lt_iff.2 h0)).1 h2
      exact absurd h (not_lt.2 this)
    · rintro (h | h)
      · exact absurd h hx
      · have := not_le.1 h
        exact (one_lt_inv₀ (zero_lt_iff.2 h0)).1 this

theorem val_one_lt_iff {K : Type*} [Field K] (A : ValuationSubring K) (x : K) :
    1 < A.valuation x ↔ x ∉ A := by
  rw [← A.valuation_le_one_iff, not_le]

theorem kSet_map {K K' : Type} [Field K] [Field K'] (p : ℕ) (ψ : HE.Cl K ≃+* HE.Cl K') (x : HE.Cl K) :
    ψ x ∈ HE.kSet (K := K') p ↔ x ∈ HE.kSet (K := K) p := by
  simp only [HE.kSet, Set.mem_setOf_eq]
  refine exists_congr fun n => and_congr Iff.rfl ?_
  rw [← map_pow, ψ.injective.eq_iff]

def pull {K L K' L' : Type*} [Field K] [Field L] [Field K'] [Field L'] [Algebra K L] [Algebra K' L']
    (f : L →+* L') (S : IntermediateField K' L') (h : ∀ k : K, f (algebraMap K L k) ∈ S) :
    IntermediateField K L :=
  { S.toSubfield.comap f with algebraMap_mem' := h }

theorem mem_pull {K L K' L' : Type*} [Field K] [Field L] [Field K'] [Field L'] [Algebra K L]
    [Algebra K' L'] (f : L →+* L') (S : IntermediateField K' L') (h : ∀ k : K, f (algebraMap K L k) ∈ S)
    (x : L) : x ∈ pull f S h ↔ f x ∈ S := Iff.rfl

end IntermediateFieldPreimage
end G
end PadicSections
