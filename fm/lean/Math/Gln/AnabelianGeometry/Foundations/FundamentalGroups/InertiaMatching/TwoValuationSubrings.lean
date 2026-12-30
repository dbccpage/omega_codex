import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.ApproximationReduction

noncomputable section

namespace PadicSections
namespace G

theorem twoValuationsApproximation_holds : TwoValuationsApproximation := by
  intro F _ V V' t a b ht0 ht1 htm haV haV' hbV' hbV
  have hvt0 : 0 < V.valuation t := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 ht0
  have ha0 : a ≠ 0 := fun h => haV' (h ▸ V'.zero_mem)
  have hb0 : b ≠ 0 := fun h => hbV (h ▸ V.zero_mem)
  have hva : V.valuation a ≤ 1 := (V.valuation_le_one_iff a).2 haV
  have hvb : 1 < V.valuation b := by
    by_contra h; push Not at h; exact hbV ((V.valuation_le_one_iff b).1 h)
  have hva' : 1 < V'.valuation a := by
    by_contra h; push Not at h; exact haV' ((V'.valuation_le_one_iff a).1 h)
  have hvb' : V'.valuation b ≤ 1 := (V'.valuation_le_one_iff b).2 hbV'
  set c := a * b⁻¹ with hc
  have hc0 : c ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hb0)
  have hvc0 : 0 < V.valuation c := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hc0
  have hvc : V.valuation c < 1 := by
    rw [hc, map_mul, map_inv₀]
    calc V.valuation a * (V.valuation b)⁻¹ ≤ 1 * (V.valuation b)⁻¹ := by gcongr
      _ < 1 := by rw [one_mul]; exact inv_lt_one_of_one_lt₀ hvb
  have hvc' : 1 < V'.valuation c := by
    rw [hc, map_mul, map_inv₀]
    have hb'0 : 0 < V'.valuation b := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hb0
    have : 1 ≤ (V'.valuation b)⁻¹ := (one_le_inv₀ hb'0).2 hvb'
    exact one_lt_mul_of_lt_of_le hva' this
  obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x : F, V.valuation x < V.valuation t ∧ 1 < V'.valuation x ∧
      V'.valuation t < V'.valuation x := by
    by_cases h : 1 < V'.valuation t
    · have ht'0 : 0 < V'.valuation t := lt_trans zero_lt_one h
      refine ⟨c * t, ?_, ?_, ?_⟩
      · rw [map_mul]
        calc V.valuation c * V.valuation t < 1 * V.valuation t := by gcongr
          _ = V.valuation t := one_mul _
      · rw [map_mul]
        exact lt_trans h (by
          calc V'.valuation t = 1 * V'.valuation t := (one_mul _).symm
            _ < V'.valuation c * V'.valuation t := by gcongr)
      · rw [map_mul]
        calc V'.valuation t = 1 * V'.valuation t := (one_mul _).symm
          _ < V'.valuation c * V'.valuation t := by gcongr
    · push Not at h
      have hct : V.valuation c ≤ V.valuation t := htm c hvc
      refine ⟨c * c, ?_, ?_, ?_⟩
      · rw [map_mul]
        calc V.valuation c * V.valuation c ≤ V.valuation c * V.valuation t := by gcongr
          _ < 1 * V.valuation t := by gcongr
          _ = V.valuation t := one_mul _
      · rw [map_mul]; exact one_lt_mul_of_lt_of_le hvc' hvc'.le
      · rw [map_mul]
        exact lt_of_le_of_lt h (one_lt_mul_of_lt_of_le hvc' hvc'.le)
  have hv1 : V.valuation (1 + x) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left]
    · exact map_one _
    · rw [map_one]; exact lt_trans hx1 ht1
  have hvtx : V.valuation (t + x) = V.valuation t := Valuation.map_add_eq_of_lt_left _ hx1
  have hv1' : V'.valuation (1 + x) = V'.valuation x := by
    rw [Valuation.map_add_eq_of_lt_right]; rw [map_one]; exact hx2
  have hvtx' : V'.valuation (t + x) = V'.valuation x := Valuation.map_add_eq_of_lt_right _ hx3
  have hx0 : V'.valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx2)
  have hf : V.valuation ((t + x) * (1 + x)⁻¹) = V.valuation t := by
    rw [map_mul, map_inv₀, hv1, hvtx, inv_one, mul_one]
  have hf' : V'.valuation ((t + x) * (1 + x)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, hv1', hvtx', mul_inv_cancel₀ hx0]
  refine ⟨(t + x) * (1 + x)⁻¹, ?_, hf, ?_, ?_⟩
  · intro h0
    rw [h0, map_zero] at hf
    exact (ne_of_gt hvt0) hf.symm
  · exact (V'.valuation_le_one_iff _).1 (le_of_eq hf')
  · apply (V'.valuation_le_one_iff _).1
    rw [map_inv₀, hf', inv_one]

end G
end PadicSections

end
