import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem mem_valuationSubring_of_isIntegral₁₁ {A R : Type} [Field A] [CommRing R] [Algebra R A]
    (w : ValuationSubring A) (h : ∀ r : R, algebraMap R A r ∈ w) (y : A) (hy : IsIntegral R y) :
    y ∈ w := by
  obtain ⟨p, hpm, hp0⟩ := hy
  let f : R →+* w := (algebraMap R A).codRestrict w h
  have hf : (algebraMap w A).comp f = algebraMap R A := by ext r; rfl
  have hint : IsIntegral w y := by
    refine ⟨p.map f, hpm.map f, ?_⟩
    rw [Polynomial.eval₂_map, hf]
    exact hp0
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := w) (K := A)).mp hint
  rw [← hz]
  exact z.2

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₁₅ {A : Type} [Field A] (w : ValuationSubring A) (y : A) :
    w.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ w := by
  by_cases hy : y = 0
  · simp [hy]
  · have h1 := Valuation.one_lt_val_iff w.valuation (inv_ne_zero hy)
    rw [inv_inv] at h1
    rw [← h1, ← ValuationSubring.valuation_le_one_iff]
    simp [hy]

theorem valuationSubring_eq_top_of_base_mem {A L : Type} [Field A] [Field L] [Algebra L A] [Algebra.IsAlgebraic L A]
    (w : ValuationSubring A) (h : ∀ r : L, algebraMap L A r ∈ w) : w = ⊤ := by
  ext y
  simp only [ValuationSubring.mem_top, iff_true]
  exact mem_valuationSubring_of_isIntegral₁₁ w h y (Algebra.IsAlgebraic.isAlgebraic y).isIntegral

end G
end PadicSections
