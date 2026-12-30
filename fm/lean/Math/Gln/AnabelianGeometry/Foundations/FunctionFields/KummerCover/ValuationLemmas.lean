import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace H

open Polynomial

theorem valuation_le_iff_div_mem₆ {L : Type} [Field L] (B : ValuationSubring L) {x t : L} (ht : t ≠ 0) :
    B.valuation x ≤ B.valuation t ↔ x / t ∈ B := by
  rw [← B.valuation_le_one_iff, map_div₀,
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht))]

theorem valuation_lt_one_iff_inv_notMem₁₂ {L : Type} [Field L] (B : ValuationSubring L) {y : L} (hy : y ≠ 0) :
    B.valuation y < 1 ↔ y⁻¹ ∉ B := by
  rw [← B.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hy), inv_inv]

theorem valuation_eq_one_of_mem_of_inv_mem₂₃ {L : Type} [Field L] {B : ValuationSubring L} {x : L} (hx0 : x ≠ 0)
    (h1 : x ∈ B) (h2 : x⁻¹ ∈ B) : B.valuation x = 1 := by
  have a1 : B.valuation x ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 h1
  have a2 : B.valuation x⁻¹ ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).2 h2
  have a0 : B.valuation x ≠ 0 := by simpa using hx0
  rw [map_inv₀] at a2
  exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 a0)).1 a2)

theorem valuation_pow_sub_pow_eq {L : Type} [Field L] (B : ValuationSubring L) {a b : L} {n : ℕ}
    (hn : 0 < n) (hnB : B.valuation (n : L) = 1) (ha : B.valuation a = 1)
    (hab : B.valuation (a - b) < 1) : B.valuation (a ^ n - b ^ n) = B.valuation (a - b) := by
  have hb : B.valuation b = 1 := by
    have h := Valuation.map_eq_of_sub_lt B.valuation (x := a) (y := b)
      (by rw [Valuation.map_sub_swap, ha]; exact hab)
    rw [h, ha]
  have haB : a ∈ B := (B.valuation_le_one_iff a).1 ha.le
  have hbB : b ∈ B := (B.valuation_le_one_iff b).1 hb.le
  set aB : B := ⟨a, haB⟩
  set bB : B := ⟨b, hbB⟩
  set GB : B := ∑ i ∈ Finset.range n, aB ^ i * bB ^ (n - 1 - i) with hGB
  have hG : ((GB : B) : L) = ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) := by
    rw [hGB]; push_cast; rfl
  rw [← geom_sum₂_mul a b n, map_mul, ← hG]
  suffices h : B.valuation (GB : L) = 1 by rw [h, one_mul]
  rw [← ValuationSubring.valuation_eq_one_iff, ← IsLocalRing.notMem_maximalIdeal,
    ← IsLocalRing.residue_eq_zero_iff]
  have hres : IsLocalRing.residue B aB = IsLocalRing.residue B bB := by
    apply Ideal.Quotient.eq.2
    rw [ValuationSubring.valuation_lt_one_iff]
    exact hab
  have hbu : IsUnit bB := (ValuationSubring.valuation_eq_one_iff B bB).2 hb
  have hnu : IsUnit (n : B) := (ValuationSubring.valuation_eq_one_iff B (n : B)).2 (by
    push_cast; exact hnB)
  have hb0 : IsLocalRing.residue B bB ≠ 0 := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff]; exact IsLocalRing.notMem_maximalIdeal.2 hbu
  have hn0 : IsLocalRing.residue B (n : B) ≠ 0 := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff]; exact IsLocalRing.notMem_maximalIdeal.2 hnu
  have : IsLocalRing.residue B GB = IsLocalRing.residue B (n : B) *
      IsLocalRing.residue B bB ^ (n - 1) := by
    rw [hGB, map_sum]
    simp only [map_mul, map_pow, hres, map_natCast]
    rw [Finset.sum_congr rfl (g := fun _ => IsLocalRing.residue B bB ^ (n - 1)) (fun i hi => by
      rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [this]
  exact mul_ne_zero hn0 (pow_ne_zero _ hb0)

theorem valuation_eval_sub_eval_le {L : Type} [Field L] (B : ValuationSubring L) (p : L[X])
    (hp : ∀ i, p.coeff i ∈ B) {z w : L} (hz : z ∈ B) (hw : w ∈ B) :
    B.valuation (p.eval z - p.eval w) ≤ B.valuation (z - w) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_le
  intro i _
  rw [← mul_sub, ← geom_sum₂_mul z w i, ← mul_assoc, map_mul]
  have h1 : B.valuation (p.coeff i * ∑ j ∈ Finset.range i, z ^ j * w ^ (i - 1 - j)) ≤ 1 := by
    rw [B.valuation_le_one_iff]
    refine B.mul_mem _ _ (hp i) (B.sum_mem fun j _ => B.mul_mem _ _ (B.pow_mem hz _) (B.pow_mem hw _))
  exact mul_le_of_le_one_left' h1

end H
end PadicSections
