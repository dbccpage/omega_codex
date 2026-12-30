import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.LeadingCoefficientProduct
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.CoefficientInduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ValuationComparison₂

theorem le_iff {F E : Type} [Field F] [Field E] (j : F →+* E) (V : ValuationSubring F)
    (W : ValuationSubring E) (hWV : W.comap j = V) (f g : F) (hg : g ≠ 0) :
    V.valuation f ≤ V.valuation g ↔ W.valuation (j f) ≤ W.valuation (j g) := by
  have hg' : j g ≠ 0 := (map_ne_zero j).2 hg
  have hvg : V.valuation g ≠ 0 := by simpa using hg
  have hwg : W.valuation (j g) ≠ 0 := by simpa using hg'
  have key : V.valuation (f / g) ≤ 1 ↔ W.valuation (j (f / g)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← hWV,
      ValuationSubring.mem_comap]
  have e1 : V.valuation f = V.valuation g * V.valuation (f / g) := by
    rw [← map_mul, mul_div_cancel₀ _ hg]
  have e2 : W.valuation (j f) = W.valuation (j g) * W.valuation (j (f / g)) := by
    rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hg]
  constructor
  · intro h
    have h1 : V.valuation (f / g) ≤ 1 :=
      Cv.le_of_mul_le_mul_left_of_ne_zero hvg (by rw [← e1, mul_one]; exact h)
    rw [e2]
    exact mul_le_of_le_one_right' (key.1 h1)
  · intro h
    have h1 : W.valuation (j (f / g)) ≤ 1 :=
      Cv.le_of_mul_le_mul_left_of_ne_zero hwg (by rw [← e2, mul_one]; exact h)
    rw [e1]
    exact mul_le_of_le_one_right' (key.2 h1)

theorem lt_one {F E : Type} [Field F] [Field E] (j : F →+* E) (V : ValuationSubring F)
    (W : ValuationSubring E) (hWV : W.comap j = V) (t : F) (ht : V.valuation t < 1) :
    W.valuation (j t) < 1 := by
  by_cases h0 : t = 0
  · rw [h0, map_zero, map_zero]; exact zero_lt_one
  have h := le_iff j V W hWV 1 t h0
  rw [map_one, map_one, map_one] at h
  exact lt_of_not_ge fun hc => (not_le.2 ht) (h.2 hc)

end ValuationComparison₂

end PadicSections.G.Mv
