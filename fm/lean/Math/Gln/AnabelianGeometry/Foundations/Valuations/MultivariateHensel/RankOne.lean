import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section

namespace PadicSections
namespace G

theorem exists_ne_zero_valuation_lt_of_ne_top {E : Type} [Field E] (O : ValuationSubring E) (hO : O ≠ ⊤) (x : E)
    (hx : x ≠ 0) : ∃ x0 : O, x0 ≠ 0 ∧ O.valuation (x0 : E) < O.valuation x := by
  obtain ⟨e, he⟩ : ∃ e : E, e ∉ O := by
    by_contra h
    push Not at h
    exact hO (eq_top_iff.mpr fun y _ => h y)
  have he0 : e ≠ 0 := fun h => he (h ▸ O.zero_mem)
  have hv : 1 < O.valuation e := by
    by_contra h
    push Not at h
    exact he (O.mem_of_valuation_le_one e h)
  have ht : O.valuation e⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv
  have htO : e⁻¹ ∈ O := O.mem_of_valuation_le_one _ ht.le
  have hvx : O.valuation x ≠ 0 := by simpa using hx
  by_cases h1 : O.valuation x ≤ 1
  · refine ⟨⟨e⁻¹ * x, O.mul_mem _ _ htO (O.mem_of_valuation_le_one x h1)⟩, ?_, ?_⟩
    · intro h
      have := congrArg Subtype.val h
      simp only [ZeroMemClass.coe_zero, mul_eq_zero, inv_eq_zero] at this
      tauto
    · show O.valuation (e⁻¹ * x) < O.valuation x
      rw [map_mul]
      calc O.valuation e⁻¹ * O.valuation x < 1 * O.valuation x :=
            mul_lt_mul_of_pos_right ht (zero_lt_iff.mpr hvx)
        _ = _ := one_mul _
  · push Not at h1
    refine ⟨⟨e⁻¹, htO⟩, ?_, lt_trans ht h1⟩
    intro h
    have := congrArg Subtype.val h
    simp only [ZeroMemClass.coe_zero, inv_eq_zero] at this
    exact he0 this

theorem exists_span_pow_valuation_lt {E : Type} [Field E] (O : ValuationSubring E) (hS : IsClosedEquicharRankOneValuedField E O)
    (π : O) (hπ : π ∈ IsLocalRing.maximalIdeal O) (x : E) (hx : x ≠ 0) :
    ∃ N : ℕ, ∀ y : O, y ∈ Ideal.span {π ^ N} → O.valuation (y : E) < O.valuation x := by
  obtain ⟨x0, hx0, hlt⟩ := exists_ne_zero_valuation_lt_of_ne_top O hS.2.1 x hx
  obtain ⟨N, hN⟩ := hS.2.2.2.1 x0 hx0 π hπ
  refine ⟨N, fun y hy => ?_⟩
  rw [Ideal.mem_span_singleton] at hy hN
  obtain ⟨u, hu⟩ := hN.trans hy
  rw [hu]
  calc O.valuation ((x0 * u : O) : E) = O.valuation (x0 : E) * O.valuation (u : E) := by
        push_cast; rw [map_mul]
    _ ≤ O.valuation (x0 : E) := mul_le_of_le_one_right' (O.valuation_le_one u)
    _ < O.valuation x := hlt

end G
end PadicSections
