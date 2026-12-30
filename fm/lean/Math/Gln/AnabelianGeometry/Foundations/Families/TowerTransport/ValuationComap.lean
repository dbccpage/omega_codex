import Mathlib

namespace PadicSections
namespace G
namespace ValuationComapStrict

theorem lt_one_iff {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A :=
  (ValuationSubring.mem_nonunits_iff A).symm.trans (ValuationSubring.mem_nonunits_iff_or A)

theorem one_lt_iff {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    1 < A.valuation x ↔ x ∉ A := by
  rw [← not_le, ValuationSubring.valuation_le_one_iff]

theorem comap_lt_one {K L : Type} [Field K] [Field L] (A : ValuationSubring L) (f : K →+* L)
    (x : K) : (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  rw [lt_one_iff, lt_one_iff, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem comap_one_lt {K L : Type} [Field K] [Field L] (A : ValuationSubring L) (f : K →+* L)
    (x : K) : 1 < (A.comap f).valuation x ↔ 1 < A.valuation (f x) := by
  rw [one_lt_iff, one_lt_iff, ValuationSubring.mem_comap]

theorem comap_ne_top {K L : Type} [Field K] [Field L] (A : ValuationSubring L) (f : K ≃+* L)
    (h : A ≠ ⊤) : A.comap (f : K →+* L) ≠ ⊤ := by
  intro h'
  apply h
  ext y
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  have : f.symm y ∈ A.comap (f : K →+* L) := by rw [h']; trivial
  rw [ValuationSubring.mem_comap] at this
  simpa using this

end ValuationComapStrict
end G
end PadicSections
