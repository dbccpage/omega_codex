import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaloisTransitivity.IntegralQuotient

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] (A : ValuationSubring K)
  [Algebra A L] [IsScalarTower A K L]

theorem exists_integral_unit_denominator₂ [FiniteDimensional K L] (B : ValuationSubring L)
    (hB : B.comap (algebraMap K L) = A) (x : L) (hx : x ∈ B) :
    ∃ s : L, IsIntegral A s ∧ IsIntegral A (x * s) ∧ B.valuation s = 1 := by
  obtain ⟨g, hg0, hgx, hgle, i0, hi0⟩ := exists_primitive_polynomial_aeval_eq_zero (L := L) A x
  have hne : ∀ i, A.valuation (g.coeff i) = 1 → i ≤ g.natDegree := by
    intro i hi
    apply le_natDegree_of_ne_zero
    intro h0; rw [h0, map_zero] at hi; exact zero_ne_one hi
  obtain ⟨h, hhH, hmax⟩ := Finset.exists_max_image
    ((Finset.range (g.natDegree + 1)).filter (fun i => A.valuation (g.coeff i) = 1)) id
    ⟨i0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hne i0 hi0)), hi0⟩⟩
  have hh1 : A.valuation (g.coeff h) = 1 := (Finset.mem_filter.1 hhH).2
  have hgt : ∀ i, h < i → A.valuation (g.coeff i) < 1 := by
    intro i hi
    refine lt_of_le_of_ne (hgle i) (fun heq => ?_)
    have := hmax i (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hne i heq)), heq⟩)
    simp only [id] at this
    omega
  have hlift : g ∈ Polynomial.lifts (algebraMap A K) :=
    (lifts_iff_coeff_lifts g).2 (fun n => ⟨⟨g.coeff n, (A.valuation_le_one_iff _).1 (hgle n)⟩, rfl⟩)
  obtain ⟨gA, hgA⟩ := hlift
  rw [coe_mapRingHom] at hgA
  set p : (integralClosure A L)[X] := gA.map (algebraMap A (integralClosure A L)) with hp
  have hpx : aeval x p = 0 := by
    rw [hp, aeval_map_algebraMap, ← aeval_map_algebraMap K x gA, hgA]
    exact hgx
  have hcoef : ∀ i, algebraMap (integralClosure A L) L (p.coeff i) = algebraMap K L (g.coeff i) := by
    intro i
    rw [hp, coeff_map, ← hgA, coeff_map, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have T := isIntegral_mul_aeval_divX_iterate p x hpx
  set Q := aeval x ((divX)^[h + 1] p) with hQ
  have hsplit : aeval x ((divX)^[h] p) =
      algebraMap (integralClosure A L) L (p.coeff h) + x * Q := by
    have h1 : (divX)^[h + 1] p = divX ((divX)^[h] p) := Function.iterate_succ_apply' _ _ _
    have h2 := congrArg (aeval x) (divX_mul_X_add ((divX)^[h] p))
    rw [map_add, map_mul, aeval_X, aeval_C, coeff_iterate_divX_subalgebra, zero_add] at h2
    rw [hQ, h1, ← h2]; ring
  have hQv : B.valuation Q < 1 := by
    rw [hQ, aeval_eq_sum_range]
    refine Valuation.map_sum_lt _ one_ne_zero (fun i _ => ?_)
    rw [Algebra.smul_def, map_mul, coeff_iterate_divX_subalgebra, hcoef]
    have h3 := (valuation_lt_one_iff_algebraMap_lt_one A B hB _).1 (hgt (i + (h + 1)) (by omega))
    have h4 : B.valuation (x ^ i) ≤ 1 := by
      rw [map_pow]; exact pow_le_one' ((B.valuation_le_one_iff _).2 hx) i
    exact (mul_le_of_le_one_right' h4).trans_lt h3
  have hxQ : B.valuation (x * Q) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((B.valuation_le_one_iff _).2 hx)).trans_lt hQv
  have hv1 : B.valuation (algebraMap (integralClosure A L) L (p.coeff h)) = 1 := by
    rw [hcoef]; exact valuation_algebraMap_eq_one_of_comap A B hB _ hh1
  refine ⟨aeval x ((divX)^[h] p), ?_, T h, ?_⟩
  · rw [hsplit]
    exact ((mem_integralClosure_iff _ _).1 (p.coeff h).2).add (T (h + 1))
  · rw [hsplit, Valuation.map_add_eq_of_lt_left _ (by rw [hv1]; exact hxQ), hv1]

theorem valuationSubring_le_of_integral_lt_one [FiniteDimensional K L] (B B' : ValuationSubring L)
    (hB : B.comap (algebraMap K L) = A) (hB' : ∀ a : A, algebraMap A L a ∈ B')
    (hc : ∀ s : L, IsIntegral A s → B'.valuation s < 1 → B.valuation s < 1) : B ≤ B' := by
  intro x hx
  obtain ⟨s, hs, hxs, hv⟩ := exists_integral_unit_denominator₂ A B hB x hx
  have hs' : s ∈ B' := mem_valuationSubring_of_isIntegral₉ A B' hB' hs
  have hxs' : x * s ∈ B' := mem_valuationSubring_of_isIntegral₉ A B' hB' hxs
  have hv' : B'.valuation s = 1 := by
    refine le_antisymm ((B'.valuation_le_one_iff _).2 hs') (not_lt.1 fun hlt => ?_)
    have := hc s hs hlt
    rw [hv] at this
    exact lt_irrefl _ this
  rw [← B'.valuation_le_one_iff] at hxs' ⊢
  rw [map_mul, hv', mul_one] at hxs'
  exact hxs'

end G
end PadicSections
