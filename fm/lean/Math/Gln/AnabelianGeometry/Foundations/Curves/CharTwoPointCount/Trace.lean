import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.OddPrimes

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace AdditiveCharTraceCharTwo

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

def tr (v : F) : F := ∑ k ∈ Finset.range 6, v ^ (2 ^ k)

omit [Fintype F] in
lemma tr_add (a b : F) : tr (a + b) = tr a + tr b := by
  unfold tr
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by rw [add_pow_char_pow])

lemma tr_sq (hq : Fintype.card F = 64) (v : F) : tr v ^ 2 = tr v := by
  unfold tr
  rw [sum_pow_char]
  have h64 : v ^ 64 = v := by rw [← hq]; exact FiniteField.pow_card v
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← pow_mul]
  norm_num
  rw [h64]
  ring

lemma tr_sq' (hq : Fintype.card F = 64) (a : F) : tr (a ^ 2) = tr a := by
  unfold tr
  have h64 : a ^ 64 = a := by rw [← hq]; exact FiniteField.pow_card a
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← pow_mul]
  norm_num
  rw [h64]
  ring

lemma tr_01 (hq : Fintype.card F = 64) (v : F) : tr v = 0 ∨ tr v = 1 := by
  have h := tr_sq hq v
  have : tr v * (tr v - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (sub_eq_zero.mp h1)

lemma tr_as (hq : Fintype.card F = 64) (a : F) : tr (a ^ 2 + a) = 0 := by
  rw [tr_add, tr_sq' hq]
  exact CharTwo.add_self_eq_zero _

omit [Fintype F] [CharP F 2] in
lemma psi_as {ψ : F → AlgebraicClosure ℚ} (hψ : IsTraceAddChar 2 ψ) (h2 : (2 : F) = 0) (a : F) :
    ψ (a ^ 2 + a) = 1 := by
  obtain ⟨h0, hadd, -, hsq⟩ := hψ
  rw [hadd, hsq, ← hadd]
  have : a + a = 0 := by linear_combination a * h2
  rw [this, h0]

end AdditiveCharTraceCharTwo
end G
end PadicSections
