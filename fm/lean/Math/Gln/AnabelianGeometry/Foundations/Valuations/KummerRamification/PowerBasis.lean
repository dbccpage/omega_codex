import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.RationalFunctionValuation
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.DistinctValuationSum
import Gln.AnabelianGeometry.Foundations.Valuations.KummerRamification.MinimalPolynomial

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

open Polynomial

variable {k' B L : Type} [Field k'] [Field B] [Field L] [Algebra k' B] [Algebra B L] [Algebra k' L]
  [IsScalarTower k' B L]

theorem exists_eq_sum_coeff_mul_pow_of_mem_adjoin_root (z y : L) (ρ : k') (M : ℕ) (hM : 0 < M) (hy : y ^ M = z - algebraMap k' L ρ)
    (E : IntermediateField B L) (hzE : z ∈ E) (x : L) (hx : x ∈ IntermediateField.adjoin E {y}) :
    ∃ c : ℕ → E, x = ∑ i ∈ Finset.range M, (c i : L) * y ^ i := by
  set P : E[X] := X ^ M - C (⟨z - algebraMap k' L ρ, sub_algebraMap_const_mem_intermediateField E hzE ρ⟩ : E) with hP
  have hPm : P.Monic := monic_X_pow_sub_C _ hM.ne'
  have hPy : aeval y P = 0 := by
    rw [hP, map_sub, map_pow, aeval_X, aeval_C, hy]; exact sub_self _
  have hint : IsIntegral E y := ⟨P, hPm, hPy⟩
  have hPdeg : P.natDegree = M := natDegree_X_pow_sub_C
  have hx' : x ∈ (IntermediateField.adjoin E {y}).toSubalgebra := hx
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨R', rfl⟩ := hx'
  have hP1 : P ≠ 1 := by
    intro h; have := congrArg natDegree h; rw [hPdeg, natDegree_one] at this; omega
  have hlt : (R' %ₘ P).natDegree < M := hPdeg ▸ natDegree_modByMonic_lt R' hPm hP1
  refine ⟨fun i => (R' %ₘ P).coeff i, ?_⟩
  have he : aeval y R' = aeval y (R' %ₘ P) := by
    conv_lhs => rw [← modByMonic_add_div R' P]
    rw [map_add, map_mul, hPy, zero_mul, add_zero]
  change aeval y R' = _
  rw [he, aeval_eq_sum_range' hlt]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]; rfl

theorem valuation_mul_root_pow_ne_of_lt (W : ValuationSubring L) (hk : ∀ c : k', algebraMap k' L c ∈ W) (z y : L)
    (ρ : k') (hπ : W.valuation (z - algebraMap k' L ρ) < 1) (hne : z - algebraMap k' L ρ ≠ 0)
    (M : ℕ) (hy : y ^ M = z - algebraMap k' L ρ) (E : IntermediateField B L)
    (hE : ∀ x ∈ E, x ∈ IntermediateField.adjoin k' {z}) (a b : E) (i j : ℕ) (hi : i < M)
    (hj : j < M) (hij : i < j) (ha : (a : L) ≠ 0) (hb : (b : L) ≠ 0) :
    W.valuation ((a : L) * y ^ i) ≠ W.valuation ((b : L) * y ^ j) := by
  intro h
  have hy0 : y ≠ 0 := by
    intro h0; apply hne; rw [← hy, h0, zero_pow (by omega)]
  have hyi : W.valuation y ^ i ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hy0)
  have hbv : W.valuation (b : L) ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  have hj' : j = i + (j - i) := by omega
  rw [map_mul, map_mul, map_pow, map_pow, hj', pow_add] at h
  have h2 : W.valuation (a : L) = W.valuation (b : L) * W.valuation y ^ (j - i) := by
    have := h; rw [mul_comm (W.valuation (a : L)), mul_comm (W.valuation (b : L)), mul_assoc] at this
    rw [mul_comm (W.valuation y ^ (j - i))] at this
    exact mul_left_cancel₀ hyi this
  have hc : ((a / b : E) : L) ∈ IntermediateField.adjoin k' {z} := hE _ (SetLike.coe_mem _)
  have hc0 : ((a / b : E) : L) ≠ 0 := by
    rw [IntermediateField.coe_div]; exact div_ne_zero ha hb
  refine valuation_root_pow_ne_valuation_of_mem_adjoin W hk z ρ hπ hne y M (by rw [← map_pow, hy]) (j - i) (by omega) (by omega) _ hc
    hc0 ?_
  rw [IntermediateField.coe_div, map_div₀, h2, mul_div_cancel_left₀ _ hbv]

theorem sum_mem_valuationSubring_iff_of_pairwise_ne (W : ValuationSubring L) (M : ℕ) (f : ℕ → L)
    (hd : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, i ≠ j → f i ≠ 0 → f j ≠ 0 →
      W.valuation (f i) ≠ W.valuation (f j)) :
    (∑ i ∈ Finset.range M, f i) ∈ W ↔ ∀ i ∈ Finset.range M, f i ∈ W := by
  constructor
  · intro h i hi
    have h1 := valuation_le_valuation_sum_of_pairwise_ne W.valuation (Finset.range M) f hd i hi
    exact (W.valuation_le_one_iff _).1 (le_trans h1 ((W.valuation_le_one_iff _).2 h))
  · intro h
    exact W.toSubring.sum_mem h

theorem algEquiv_mem_valuationSubring_iff_of_scales_root (W : ValuationSubring L) (hk : ∀ c : k', algebraMap k' L c ∈ W) (z y : L)
    (ρ : k') (hπ : W.valuation (z - algebraMap k' L ρ) < 1) (hne : z - algebraMap k' L ρ ≠ 0)
    (M : ℕ) (hM : 0 < M) (hy : y ^ M = z - algebraMap k' L ρ) (E : IntermediateField B L)
    (hzE : z ∈ E) (hE : ∀ x ∈ E, x ∈ IntermediateField.adjoin k' {z}) (ξ : k') (hξ : ξ ≠ 0)
    (σ : L ≃ₐ[E] L) (hσ : σ y = algebraMap k' L ξ * y) (x : L)
    (hx : x ∈ IntermediateField.adjoin E {y}) : σ x ∈ W ↔ x ∈ W := by
  obtain ⟨c, rfl⟩ := exists_eq_sum_coeff_mul_pow_of_mem_adjoin_root z y ρ M hM hy E hzE x hx
  have hξ1 : ∀ i, W.valuation (algebraMap k' L ξ ^ i) = 1 := fun i => by
    rw [map_pow, valuation_constant_eq_one₂ W hk hξ, one_pow]
  set f : ℕ → L := fun i => (c i : L) * y ^ i with hf
  set g : ℕ → L := fun i => algebraMap k' L ξ ^ i * f i with hg
  have hd : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, i ≠ j → f i ≠ 0 → f j ≠ 0 →
      W.valuation (f i) ≠ W.valuation (f j) := by
    intro i hi j hj hij hfi hfj
    have hci : (c i : L) ≠ 0 := left_ne_zero_of_mul hfi
    have hcj : (c j : L) ≠ 0 := left_ne_zero_of_mul hfj
    rcases lt_or_gt_of_ne hij with h | h
    · exact valuation_mul_root_pow_ne_of_lt W hk z y ρ hπ hne M hy E hE (c i) (c j) i j
        (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h hci hcj
    · exact (valuation_mul_root_pow_ne_of_lt W hk z y ρ hπ hne M hy E hE (c j) (c i) j i
        (Finset.mem_range.1 hj) (Finset.mem_range.1 hi) h hcj hci).symm
  have hval : ∀ i, W.valuation (g i) = W.valuation (f i) := fun i => by
    simp only [hg]; rw [map_mul, hξ1, one_mul]
  have hd' : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, i ≠ j → g i ≠ 0 → g j ≠ 0 →
      W.valuation (g i) ≠ W.valuation (g j) := by
    intro i hi j hj hij hgi hgj
    rw [hval, hval]
    exact hd i hi j hj hij (right_ne_zero_of_mul hgi) (right_ne_zero_of_mul hgj)
  have hs : σ (∑ i ∈ Finset.range M, f i) = ∑ i ∈ Finset.range M, g i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : σ (c i : L) = c i := σ.commutes (c i)
    simp only [hf, hg]
    rw [map_mul, map_pow, hσ, hc, mul_pow]; ring
  change σ (∑ i ∈ Finset.range M, f i) ∈ W ↔ (∑ i ∈ Finset.range M, f i) ∈ W
  rw [hs, sum_mem_valuationSubring_iff_of_pairwise_ne W M g hd', sum_mem_valuationSubring_iff_of_pairwise_ne W M f hd]
  refine forall₂_congr fun i _ => ?_
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, hval]

end GenusZeroPrimeToP
end G
end PadicSections
