import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.IntegralTruncations

namespace PadicSections
namespace G
open Polynomial

theorem aeval_iterate_divX_eq_mul_succ_add_coeff {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (x : S) (p : R[X])
    (m : ℕ) : aeval x (divX^[m] p) = x * aeval x (divX^[m + 1] p) + algebraMap R S (p.coeff m) := by
  have h := X_mul_divX_add (divX^[m] p)
  have h' := congrArg (aeval x) h
  simp only [map_add, map_mul, aeval_X, aeval_C] at h'
  rw [Function.iterate_succ_apply', ← h', coeff_iterate_divX₂, zero_add]

theorem valuation_algebraMap_lt_one_of_comap_eq₂ {K F : Type*} [Field K] [Field F] [Algebra K F] (A : ValuationSubring K)
    (w : ValuationSubring F) (hw : w.comap (algebraMap K F) = A) (k : K)
    (hk : A.valuation k < 1) : w.valuation (algebraMap K F k) < 1 := by
  by_cases hk0 : k = 0
  · simp [hk0]
  have h1 : k⁻¹ ∉ A := by
    rw [← A.valuation_le_one_iff, map_inv₀, not_le]
    exact one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hk0, hk⟩
  have h2 : algebraMap K F k⁻¹ ∉ w := by
    intro h; apply h1; rw [← hw]; exact h
  rw [← w.valuation_le_one_iff, not_le, map_inv₀, map_inv₀] at h2
  have h3 : w.valuation (algebraMap K F k) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact (_root_.map_ne_zero _).2 hk0
  exact (one_lt_inv_iff₀.1 h2).2

theorem exists_integral_unit_denominator {K F : Type*} [Field K] [Field F] [Algebra K F] (A : ValuationSubring K)
    [Algebra A F] [IsScalarTower A K F] (w : ValuationSubring F)
    (hw : w.comap (algebraMap K F) = A) (x : F) (hxa : IsAlgebraic K x) (hx : x ∈ w) :
    ∃ t : F, IsIntegral A t ∧ IsIntegral A (t * x) ∧ w.valuation t = 1 := by
  classical
  obtain ⟨p, hp0, hpx⟩ := hxa
  have hne : p.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by simpa using hp0)
  obtain ⟨i0, hi0, hmax⟩ := p.support.exists_max_image (fun i => A.valuation (p.coeff i)) hne
  set T := p.support.filter (fun i => A.valuation (p.coeff i) = A.valuation (p.coeff i0)) with hT
  have hTne : T.Nonempty := ⟨i0, Finset.mem_filter.2 ⟨hi0, rfl⟩⟩
  set j := T.max' hTne with hjdef
  have hjT : j ∈ T := T.max'_mem hTne
  have hjS : j ∈ p.support := (Finset.mem_filter.1 hjT).1
  have hjv : A.valuation (p.coeff j) = A.valuation (p.coeff i0) := (Finset.mem_filter.1 hjT).2
  have hcj : p.coeff j ≠ 0 := mem_support_iff.1 hjS
  have hvj : A.valuation (p.coeff j) ≠ 0 := by rwa [Ne, Valuation.zero_iff]
  have hle : ∀ i, A.valuation (p.coeff i) ≤ A.valuation (p.coeff j) := by
    intro i
    by_cases hi : i ∈ p.support
    · rw [hjv]; exact hmax i hi
    · rw [notMem_support_iff.1 hi, map_zero]; exact zero_le
  have hlt : ∀ i, j < i → A.valuation (p.coeff i) < A.valuation (p.coeff j) := by
    intro i hi
    by_cases hiS : i ∈ p.support
    · refine lt_of_le_of_ne (hle i) (fun h => ?_)
      have : i ∈ T := Finset.mem_filter.2 ⟨hiS, h.trans hjv⟩
      exact absurd (T.le_max' i this) (by rw [← hjdef]; omega)
    · rw [notMem_support_iff.1 hiS, map_zero]
      exact lt_of_le_of_ne zero_le (Ne.symm hvj)
  set p1 := C (p.coeff j)⁻¹ * p with hp1
  have hc1 : ∀ i, p1.coeff i = (p.coeff j)⁻¹ * p.coeff i := fun i => coeff_C_mul _
  have hv1 : ∀ i, A.valuation (p1.coeff i) = A.valuation (p.coeff i) / A.valuation (p.coeff j) := by
    intro i; rw [hc1, map_mul, map_inv₀, div_eq_inv_mul]
  have hin : ∀ i, p1.coeff i ∈ A := by
    intro i
    rw [← A.valuation_le_one_iff, hv1]
    exact (div_le_one₀ (zero_lt_iff.2 hvj)).2 (hle i)
  have hlift : p1 ∈ lifts (algebraMap A K) := by
    rw [lifts_iff_coeff_lifts]
    intro n; exact ⟨⟨_, hin n⟩, rfl⟩
  obtain ⟨p2, hp2⟩ := (mem_lifts p1).1 hlift
  have hc2 : ∀ i, algebraMap A K (p2.coeff i) = (p.coeff j)⁻¹ * p.coeff i := by
    intro i; rw [← hc1, ← hp2, coeff_map]
  have hz2 : aeval x p2 = 0 := by
    rw [← aeval_map_algebraMap K, hp2, hp1, map_mul, hpx, mul_zero]
  have hm2 : ∀ i, w.valuation (algebraMap A F (p2.coeff (i + (j + 1)))) < 1 := by
    intro i
    rw [IsScalarTower.algebraMap_apply A K F]
    apply valuation_algebraMap_lt_one_of_comap_eq₂ A w hw
    rw [hc2, map_mul, map_inv₀, ← div_eq_inv_mul]
    exact (div_lt_one₀ (zero_lt_iff.2 hvj)).2 (hlt _ (by omega))
  have hy1 : w.valuation (aeval x (divX^[j + 1] p2)) < 1 := by
    rw [aeval_eq_sum_range]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro i _
    rw [Algebra.smul_def, map_mul, coeff_iterate_divX₂]
    have hxp : w.valuation (x ^ i) ≤ 1 := by
      rw [map_pow]; exact pow_le_one' ((w.valuation_le_one_iff x).2 hx) i
    exact mul_lt_one_of_lt_of_le (hm2 i) hxp
  have hone : algebraMap A F (p2.coeff j) = 1 := by
    rw [IsScalarTower.algebraMap_apply A K F, hc2, inv_mul_cancel₀ hcj, map_one]
  have hxw : w.valuation x ≤ 1 := (w.valuation_le_one_iff x).2 hx
  have hv : w.valuation (aeval x (divX^[j] p2)) = 1 := by
    rw [aeval_iterate_divX_eq_mul_succ_add_coeff, hone, add_comm]
    apply Valuation.map_one_add_of_lt
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hxw) hy1
  refine ⟨aeval x (divX^[j] p2), isIntegral_aeval_iterate_divX x p2 hz2 j, ?_, hv⟩
  obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := by
    rcases Nat.eq_zero_or_eq_succ_pred j with h | h
    · exfalso
      rw [h, Function.iterate_zero_apply, hz2, map_zero] at hv
      exact zero_ne_one hv
    · exact ⟨_, h⟩
  have hr := aeval_iterate_divX_eq_mul_succ_add_coeff x p2 j'
  rw [← hj'] at hr
  have : aeval x (divX^[j] p2) * x = aeval x (divX^[j'] p2) - algebraMap A F (p2.coeff j') := by
    rw [hr]; ring
  rw [this]
  exact (isIntegral_aeval_iterate_divX x p2 hz2 j').sub isIntegral_algebraMap

end G
end PadicSections
