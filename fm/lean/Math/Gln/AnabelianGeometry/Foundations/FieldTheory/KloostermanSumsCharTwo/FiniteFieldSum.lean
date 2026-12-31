import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KloostermanSumsCharTwo.TracePolynomial

namespace PadicSections
namespace G

open Finset

variable {F : Type} [Field F] [Fintype F]

theorem inv_eq_pow_62_of_card_eq_64 (hq : Fintype.card F = 64) (x : F) : x⁻¹ = x ^ 62 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h : x ^ 63 = 1 := by
      have := FiniteField.pow_card_sub_one_eq_one x hx; rwa [hq] at this
    have h' : x * x ^ 62 = 1 := by rw [← pow_succ']; exact h
    exact (eq_inv_of_mul_eq_one_right h').symm

theorem sum_pow_eq_ite_of_card_eq_64 (hq : Fintype.card F = 64) (i : ℕ) (hi : 0 < i) :
    ∑ x : F, x ^ i = if 63 ∣ i then -1 else 0 := by
  classical
  let φ : Fˣ ↪ F := ⟨fun x ↦ x, Units.val_injective⟩
  have : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  calc
    ∑ x : F, x ^ i = ∑ x ∈ univ \ {(0 : F)}, x ^ i := by
      rw [← sum_sdiff ({0} : Finset F).subset_univ, sum_singleton, zero_pow hi.ne', add_zero]
    _ = ∑ x : Fˣ, (x ^ i : F) := by simp [φ, ← this, univ.sum_map φ]
    _ = if 63 ∣ i then -1 else 0 := by rw [FiniteField.sum_pow_units F i, hq]

theorem sum_crossTerm_card64_eq_one_add [CharP F 2] (hq : Fintype.card F = 64) (t : F) :
    ∑ x : F, (TraceCrossPoly64 x + TraceCrossPoly64 (t * x⁻¹) + TracePoly64 x * TracePoly64 (t * x⁻¹)) *
      x⁻¹ ^ 3 = 1 + t := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  simp_rw [inv_eq_pow_62_of_card_eq_64 hq]
  unfold TraceCrossPoly64 TracePoly64
  ring_nf
  simp only [sum_add_distrib, ← sum_mul]
  simp (disch := norm_num) only [sum_pow_eq_ite_of_card_eq_64 hq]
  norm_num
  linear_combination (-1 - t) * h2

end G
end PadicSections
