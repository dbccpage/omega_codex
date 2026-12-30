import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.DualPairFactorization

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {F : Type*} [Field F]

def truncPolynomial (a : ℕ → F) (c : ℕ) : F[X] := ∑ i ∈ Finset.range (c + 1), C (a i) * X ^ i

theorem coeff_truncPolynomial (a : ℕ → F) (c i : ℕ) :
    (truncPolynomial a c).coeff i = if i ≤ c then a i else 0 := by
  unfold truncPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

theorem natDegree_truncPolynomial_le (a : ℕ → F) (c : ℕ) : (truncPolynomial a c).natDegree ≤ c := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_truncPolynomial, if_neg (by exact_mod_cast not_le.2 hi)]

theorem coe_truncPolynomial_eq_mk (a : ℕ → F) (c : ℕ) (hz : ∀ i, c < i → a i = 0) :
    ((truncPolynomial a c : F[X]) : PowerSeries F) = PowerSeries.mk a := by
  ext i
  rw [coeff_coe, coeff_truncPolynomial, PowerSeries.coeff_mk]
  split_ifs with h
  · rfl
  · exact (hz i (not_le.1 h)).symm

theorem coe_prod_one_sub_C_mul_X (B : Multiset F) :
    (((B.map fun b => 1 - C b * X).prod : F[X]) : PowerSeries F) =
      (B.map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod := by
  rw [← coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun b _ => ?_
  simp [coeToPowerSeries.ringHom_apply]

theorem exists_dual_powerSeries_factorization {F : Type*} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F] [Infinite F]
    {a a' : ℕ → F} {c : ℕ} {q κ : F} (hq : ‖q‖ = 1) (ha0 : a 0 = 1) (ha'0 : a' 0 = 1)
    (hn : ∀ i, ‖a i‖ ≤ 1) (hn' : ∀ i, ‖a' i‖ ≤ 1) (hz : ∀ i, c < i → a i = 0)
    (hz' : ∀ i, c < i → a' i = 0) (hd : ∀ i ≤ c, a' i = κ * q ^ i * a (c - i)) :
    ∃ B : Multiset F, B.card = c ∧ (∀ b ∈ B, ‖b‖ = 1) ∧
      PowerSeries.mk a = (B.map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod ∧
      PowerSeries.mk a' =
        ((B.map fun b => q / b).map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod ∧
      κ * (B.map fun b => -b).prod = 1 := by
  have hcn : ∀ (x : ℕ → F), (∀ i, ‖x i‖ ≤ 1) → ∀ i, ‖(truncPolynomial x c).coeff i‖ ≤ 1 := by
    intro x hx i
    rw [coeff_truncPolynomial]
    split_ifs
    · exact hx i
    · simp
  obtain ⟨B, hB, hBn, hP, hQ, hk⟩ := exists_dual_factorization_of_coeff_symm (P := truncPolynomial a c) (Q := truncPolynomial a' c) hq
    (by rw [coeff_truncPolynomial, if_pos (Nat.zero_le _), ha0])
    (by rw [coeff_truncPolynomial, if_pos (Nat.zero_le _), ha'0]) (hcn a hn) (hcn a' hn')
    (natDegree_truncPolynomial_le a c) (natDegree_truncPolynomial_le a' c)
    (fun i hi => by rw [coeff_truncPolynomial, coeff_truncPolynomial, if_pos hi, if_pos (Nat.sub_le c i), hd i hi])
  refine ⟨B, hB, hBn, ?_, ?_, hk⟩
  · rw [← coe_truncPolynomial_eq_mk a c hz, hP, coe_prod_one_sub_C_mul_X]
  · rw [← coe_truncPolynomial_eq_mk a' c hz', hQ, coe_prod_one_sub_C_mul_X]

end FunctionFieldLFunctionRoots
end G
end PadicSections
