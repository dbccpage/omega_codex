import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace BivariateCoefficientTable

open Polynomial

variable {K : Type} [CommRing K]

def polyOf (m e : ℕ) (cf : ℕ → ℕ → K) : Polynomial (Polynomial K) :=
  ∑ b ∈ Finset.range (m + 1), monomial b (∑ a ∈ Finset.range (e + 1), monomial a (cf a b))

theorem polyOf_coeff (m e : ℕ) (cf : ℕ → ℕ → K) (b : ℕ) :
    (polyOf m e cf).coeff b =
      if b < m + 1 then ∑ a ∈ Finset.range (e + 1), monomial a (cf a b) else 0 := by
  unfold polyOf
  rw [finsetSum_coeff]
  simp_rw [coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (m + 1)) b]
  simp [Finset.mem_range]

theorem polyOf_coeff_coeff (m e : ℕ) (cf : ℕ → ℕ → K) {a b : ℕ} (ha : a < e + 1) (hb : b < m + 1) :
    ((polyOf m e cf).coeff b).coeff a = cf a b := by
  rw [polyOf_coeff, if_pos hb, finsetSum_coeff]
  simp_rw [coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (e + 1)) a]
  simp [Finset.mem_range, ha]

theorem polyOf_natDegree_coeff (m e : ℕ) (cf : ℕ → ℕ → K) (b : ℕ) :
    ((polyOf m e cf).coeff b).natDegree ≤ e := by
  rw [polyOf_coeff]
  split_ifs
  · refine natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
    exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
  · simp

theorem polyOf_eval {R : Type} [CommRing R] (m e : ℕ) (cf : ℕ → ℕ → K) (θ : K[X] →+* R) (Y : R) :
    ((polyOf m e cf).map θ).eval Y =
      ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (e + 1), θ (C (cf a b)) * θ X ^ a * Y ^ b := by
  unfold polyOf
  rw [Polynomial.map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_monomial, eval_monomial, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]

theorem eq_polyOf (G : Polynomial (Polynomial K)) (m e : ℕ) (hm : G.natDegree ≤ m)
    (he : ∀ b, (G.coeff b).natDegree ≤ e) :
    G = polyOf m e (fun a b => (G.coeff b).coeff a) := by
  ext b a
  rw [polyOf_coeff]
  split_ifs with hb
  · rw [finsetSum_coeff]
    simp_rw [coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range (e + 1)) a]
    split_ifs with ha
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt]
      exact lt_of_le_of_lt (he b) (by simpa [Finset.mem_range] using ha)
  · rw [coeff_eq_zero_of_natDegree_lt (p := G) (by omega)]

theorem ae_const (U : Ultrafilter ℕ) (f : ℕ → ℕ) (B : ℕ) (h : ∀ᶠ i in (U : Filter ℕ), f i ≤ B) :
    ∃ v ≤ B, ∀ᶠ i in (U : Filter ℕ), f i = v := by
  have h1 : (⋃ v ∈ (Finset.range (B + 1) : Set ℕ), {i | f i = v}) ∈ U := by
    refine Filter.mem_of_superset h fun i hi => ?_
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio, exists_prop]
    exact ⟨f i, by simp only [Set.mem_ofPred_eq] at hi; omega, rfl⟩
  obtain ⟨v, hv, hvU⟩ := (Ultrafilter.finite_biUnion_mem_iff (Finset.range (B + 1)).finite_toSet).1 h1
  exact ⟨v, by simpa using hv, hvU⟩

end BivariateCoefficientTable
end G
end PadicSections
