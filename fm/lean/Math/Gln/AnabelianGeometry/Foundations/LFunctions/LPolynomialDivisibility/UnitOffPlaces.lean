import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDivisibility.ExceptionalSet

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open KummerReductionSourceData

private lemma valuation_algebraMap_const_eq_one₈ {K : Type} [Field K] {k : Type} [Field k] [Algebra k K]
    (v : ValuationSubring K) (hv : ∀ x : k, algebraMap k K x ∈ v) (x : k) (hx : x ≠ 0) :
    v.valuation (algebraMap k K x) = 1 := by
  have h1 : v.valuation (algebraMap k K x) ≤ 1 := (v.valuation_le_one_iff _).2 (hv x)
  have h2 : v.valuation (algebraMap k K x⁻¹) ≤ 1 := (v.valuation_le_one_iff _).2 (hv x⁻¹)
  have h0 : algebraMap k K x ≠ 0 := by simpa using hx
  have hm : v.valuation (algebraMap k K x) * v.valuation (algebraMap k K x⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one]
  apply le_antisymm h1
  by_contra hlt
  rw [not_le] at hlt
  have : v.valuation (algebraMap k K x) * v.valuation (algebraMap k K x⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le hlt h2
  rw [hm] at this
  exact lt_irrefl _ this

theorem baUnit_holds : SourceMonomialIsSUnit := by
  intro p K _ X hX n a
  obtain ⟨-, -, -, -, -, -, -, -, hh, hcw, -, -⟩ := hX
  refine ⟨?_, fun v hv hvS => ?_⟩
  · unfold ba
    refine mul_ne_zero ?_ ?_
    · exact Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (by simpa using hcw w)
    · exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hh i).1
  · unfold ba
    rw [map_mul, map_prod, map_prod]
    rw [Finset.prod_eq_one fun w _ => by
          rw [map_pow, valuation_algebraMap_const_eq_one₈ v hv.2 _ (hcw w), one_pow],
        Finset.prod_eq_one fun i _ => by rw [map_pow, (hh i).2 v hv hvS, one_pow], one_mul]

end SUnitExceptionalSet
end G
end PadicSections
