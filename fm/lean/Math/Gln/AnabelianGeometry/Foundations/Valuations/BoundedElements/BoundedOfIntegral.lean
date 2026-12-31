import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.PolynomialBound

noncomputable section

namespace PadicSections.G.ValuationBoundOfIntegral

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.StandardBoundingSetNorthcott PadicSections.G.ValuationBoundedElements PadicSections.G.IntegralPowerLifting PadicSections.G.ValuationBoundMvPolynomial Polynomial

theorem exists_bounded_of_isIntegralElem (p d : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k] (z : k)
    (hz : (mvPolynomialToExtensionField p d k).IsIntegralElem z) : ∃ E, Bd p d k E z := by
  classical
  obtain ⟨q, hqm, hqz⟩ := hz
  set n := q.natDegree
  let E0 := (Finset.range n).sup fun i => (q.coeff i).totalDegree
  refine ⟨E0, ?_⟩
  rw [bounded_iff_valuation_le_pow]
  intro w
  by_contra hlt
  push_neg at hlt
  set v := w.valuation
  have hmu : 1 ≤ mu p d k w ^ E0 := one_le_pow₀ (one_le_boundingValue w)
  have hz1 : 1 < v z := lt_of_le_of_lt hmu hlt
  have hz0 : 0 < v z := lt_of_lt_of_le zero_lt_one hz1.le
  have hn : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqm this
    rw [hq1, eval₂_one] at hqz
    exact one_ne_zero hqz
  have hsum := hqm.as_sum
  rw [hsum, eval₂_add, eval₂_X_pow, eval₂_finset_sum] at hqz
  have hzn : z ^ n = -∑ i ∈ Finset.range n, eval₂ (mvPolynomialToExtensionField p d k) z (C (q.coeff i) * X ^ i) := by
    rw [eq_neg_iff_add_eq_zero]; exact hqz
  have hlt2 : v (∑ i ∈ Finset.range n, eval₂ (mvPolynomialToExtensionField p d k) z (C (q.coeff i) * X ^ i)) <
      v (z ^ n) := by
    refine Valuation.map_sum_lt _ (by rw [map_pow]; exact (pow_pos hz0 n).ne') ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_pow, map_pow]
    have hci : v (mvPolynomialToExtensionField p d k (q.coeff i)) ≤ mu p d k w ^ E0 := by
      have h1 := (bounded_iff_valuation_le_pow _ _).mp (boundedElement_totalDegree (k := k) (q.coeff i)) w
      refine h1.trans (pow_le_pow_right₀ (one_le_boundingValue w) ?_)
      exact Finset.le_sup (f := fun i => (q.coeff i).totalDegree) (Finset.mem_range.mpr hi)
    calc v (mvPolynomialToExtensionField p d k (q.coeff i)) * v z ^ i ≤ mu p d k w ^ E0 * v z ^ i :=
          mul_le_mul' hci le_rfl
      _ < v z * v z ^ i := mul_lt_mul_of_pos_right hlt (pow_pos hz0 i)
      _ = v z ^ (i + 1) := by rw [pow_succ, mul_comm]
      _ ≤ v z ^ n := pow_le_pow_right₀ hz1.le (by omega)
  rw [hzn, Valuation.map_neg] at hlt2
  exact lt_irrefl _ hlt2

end PadicSections.G.ValuationBoundOfIntegral
