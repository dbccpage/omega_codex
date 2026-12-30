import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {F : Type} [Field F] [Finite F]

theorem valuation_ratFunc_C_eq_one (A : ValuationSubring (RatFunc F)) (c : F) (hc : c ≠ 0) :
    A.valuation (RatFunc.C c) = 1 := by
  have : Fintype F := Fintype.ofFinite F
  have h1 : c ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one c hc
  have hn : Fintype.card F - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := F); omega
  have h2 : A.valuation (RatFunc.C c) ^ (Fintype.card F - 1) = 1 := by
    rw [← map_pow, ← map_pow, h1, map_one, map_one]
  rcases lt_trichotomy (A.valuation (RatFunc.C c)) 1 with h | h | h
  · exact absurd h2 (ne_of_lt (pow_lt_one₀ zero_le' h hn))
  · exact h
  · exact absurd h2 (ne_of_gt (one_lt_pow₀ h hn))

theorem valuation_ratFunc_C_le_one (A : ValuationSubring (RatFunc F)) (c : F) :
    A.valuation (RatFunc.C c) ≤ 1 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, map_zero]; exact zero_le'
  · exact (valuation_ratFunc_C_eq_one A c hc).le

theorem valuation_poly_lt_X_pow_of_natDegree_lt (A : ValuationSubring (RatFunc F)) (hX : 1 < A.valuation RatFunc.X)
    (P : F[X]) (d : ℕ) (hd : P.natDegree < d) :
    A.valuation (algebraMap F[X] (RatFunc F) P) < A.valuation RatFunc.X ^ d := by
  have hpos : (0 : _) < A.valuation RatFunc.X := lt_trans zero_lt_one hX
  rw [as_sum_range_C_mul_X_pow' P hd, map_sum]
  apply Valuation.map_sum_lt _ (pow_ne_zero _ hpos.ne')
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow]
  calc A.valuation (RatFunc.C (P.coeff i)) * A.valuation RatFunc.X ^ i
      ≤ A.valuation RatFunc.X ^ i := mul_le_of_le_one_left zero_le' (valuation_ratFunc_C_le_one A _)
    _ < A.valuation RatFunc.X ^ d := pow_lt_pow_right₀ hX hi

end G
end PadicSections
