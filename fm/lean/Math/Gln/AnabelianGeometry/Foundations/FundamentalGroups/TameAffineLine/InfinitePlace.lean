import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.GaloisStatements

noncomputable section
namespace PadicSections
namespace G

open Polynomial

variable {F : Type} [Field F] [Finite F]

theorem ratFunc_valuation_algebraMap_const_eq_one (v : ValuationSubring (RatFunc F)) (c : F) (hc : c ≠ 0) :
    v.valuation (algebraMap F (RatFunc F) c) = 1 := by
  have := Fintype.ofFinite F
  have h1 : c ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one c hc
  have h2 : v.valuation (algebraMap F (RatFunc F) c) ^ (Fintype.card F - 1) = 1 := by
    rw [← map_pow, ← map_pow, h1, map_one, map_one]
  have hq : Fintype.card F - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := F); omega
  exact (pow_eq_one_iff.1 h2).resolve_right hq

theorem ratFunc_valuation_poly_le_X_pow_natDegree (v : ValuationSubring (RatFunc F)) (hX : 1 < v.valuation RatFunc.X) (P : F[X]) :
    v.valuation (algebraMap F[X] (RatFunc F) P) ≤ v.valuation RatFunc.X ^ P.natDegree := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow, map_mul, map_pow, RatFunc.algebraMap_X]
  have hc : v.valuation (algebraMap F[X] (RatFunc F) (C (P.coeff i))) ≤ 1 := by
    by_cases h0 : P.coeff i = 0
    · rw [h0, map_zero, map_zero, map_zero]; exact zero_le_one' _
    · rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ratFunc_valuation_algebraMap_const_eq_one v _ h0]
  calc v.valuation (algebraMap F[X] (RatFunc F) (C (P.coeff i))) * v.valuation RatFunc.X ^ i
      ≤ 1 * v.valuation RatFunc.X ^ P.natDegree :=
        mul_le_mul' hc (pow_le_pow_right₀ hX.le (by omega))
    _ = _ := one_mul _

theorem ratFunc_valuation_poly_eq_X_pow_natDegree (v : ValuationSubring (RatFunc F)) (hX : 1 < v.valuation RatFunc.X) (P : F[X])
    (hP : P ≠ 0) :
    v.valuation (algebraMap F[X] (RatFunc F) P) = v.valuation RatFunc.X ^ P.natDegree := by
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP
  have hmain : v.valuation (algebraMap F[X] (RatFunc F) (C P.leadingCoeff * X ^ P.natDegree)) =
      v.valuation RatFunc.X ^ P.natDegree := by
    rw [map_mul, map_pow, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, ratFunc_valuation_algebraMap_const_eq_one v _ hlc, one_mul]
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
  · conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
    rw [h0, pow_zero, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    exact ratFunc_valuation_algebraMap_const_eq_one v _ (by simpa [Polynomial.leadingCoeff, h0] using hlc)
  · conv_lhs => rw [← eraseLead_add_C_mul_X_pow P]
    rw [map_add, Valuation.map_add_eq_of_lt_right _ ?_, hmain]
    rw [hmain]
    calc v.valuation (algebraMap F[X] (RatFunc F) P.eraseLead)
        ≤ v.valuation RatFunc.X ^ P.eraseLead.natDegree := ratFunc_valuation_poly_le_X_pow_natDegree v hX _
      _ ≤ v.valuation RatFunc.X ^ (P.natDegree - 1) :=
          pow_le_pow_right₀ hX.le (eraseLead_natDegree_le P)
      _ < v.valuation RatFunc.X ^ P.natDegree := pow_lt_pow_right₀ hX (by omega)

theorem ratFunc_mem_iff_natDegree_num_le_denom (v : ValuationSubring (RatFunc F)) (hX : 1 < v.valuation RatFunc.X)
    (f : RatFunc F) : f ∈ v ↔ f = 0 ∨ f.num.natDegree ≤ f.denom.natDegree := by
  by_cases hf : f = 0
  · simp [hf]
  · have hn : f.num ≠ 0 := RatFunc.num_ne_zero hf
    have hd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
    rw [← v.valuation_le_one_iff]
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [map_div₀, ratFunc_valuation_poly_eq_X_pow_natDegree v hX _ hn, ratFunc_valuation_poly_eq_X_pow_natDegree v hX _ hd]
    have h0 : (0 : v.ValueGroup) < v.valuation RatFunc.X ^ f.denom.natDegree :=
      pow_pos (zero_lt_one.trans hX) _
    rw [div_le_one₀ h0, pow_le_pow_iff_right₀ hX]
    simp [hf]

theorem uniquePoleValuationRing_holds : UniquePoleValuationRing := by
  intro F _ _ v₁ v₂ h₁ h₂
  ext f
  rw [ratFunc_mem_iff_natDegree_num_le_denom v₁ h₁, ratFunc_mem_iff_natDegree_num_le_denom v₂ h₂]

end G
end PadicSections
