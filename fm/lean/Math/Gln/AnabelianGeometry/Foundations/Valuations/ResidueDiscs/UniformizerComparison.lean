import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.ValuesOnDiscs
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.DiscMembership

noncomputable section

open PadicSections.B PadicSections.V PadicSections.G.FrobeniusTraceConstantExtension PadicSections.G.UnramifiedGaloisCover

namespace PadicSections
namespace G
namespace ValuationComapComparison

section Val
variable {E F : Type} [Field E] [Field F] [Algebra E F]

theorem isval_mul {P : HPlace E F} {f h : F} {a b : E} (ha : IsValueAtPlace P f a)
    (hb : IsValueAtPlace P h b) (hb0 : b ≠ 0) : IsValueAtPlace P (f * h) (a * b) := by
  have h1 := valuation_eq_one_of_value_ne_zero₆ hb hb0
  unfold IsValueAtPlace at *
  have e : f * h - algebraMap E F (a * b) =
      (f - algebraMap E F a) * h + algebraMap E F a * (h - algebraMap E F b) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, h1, mul_one]; exact ha
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.1.valuation_le_one_iff _).2 (P.2.1 a))) hb

theorem isVal_pow_of_ne_zero {P : HPlace E F} {f : F} {a : E} (ha : IsValueAtPlace P f a) (ha0 : a ≠ 0)
    (n : ℕ) : IsValueAtPlace P (f ^ n) (a ^ n) := by
  induction n with
  | zero => simp [IsValueAtPlace]
  | succ n ih => rw [pow_succ, pow_succ]; exact isval_mul ih ha ha0

theorem isVal_one₂ (P : HPlace E F) : IsValueAtPlace P (1 : F) (1 : E) := by simp [IsValueAtPlace]

theorem isVal_ite_one {P : HPlace E F} (c : Prop) [Decidable c] {f : F} {a : E}
    (ha : c → IsValueAtPlace P f a) : IsValueAtPlace P (if c then f else 1) (if c then a else 1) := by
  split_ifs with h
  · exact ha h
  · exact isVal_one₂ P

end Val

section Gen
variable {A B : Type} [Field A] [Field B]

theorem lt_one_iff_inv (O : ValuationSubring B) {z : B} (hz : z ≠ 0) :
    O.valuation z < 1 ↔ z⁻¹ ∉ O := by
  rw [← O.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by
    rw [Valuation.ne_zero_iff]; exact hz)), not_le]

theorem lt_one_of_comap (φ : A →+* B) {OA : ValuationSubring A} {OB : ValuationSubring B}
    (h : OB.comap φ = OA) {x : A} (hx : OA.valuation x < 1) : OB.valuation (φ x) < 1 := by
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero]; exact zero_lt_one
  rw [lt_one_iff_inv OA hx0] at hx
  rw [lt_one_iff_inv OB ((map_ne_zero φ).2 hx0), ← map_inv₀]
  intro hm
  apply hx
  rw [← h]
  exact hm

theorem eq_one_of_comap (φ : A →+* B) {OA : ValuationSubring A} {OB : ValuationSubring B}
    (h : OB.comap φ = OA) {x : A} (hx : OA.valuation x = 1) : OB.valuation (φ x) = 1 := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have h1 : x ∈ OA := (OA.valuation_le_one_iff x).1 hx.le
  have h2 : x⁻¹ ∈ OA := (OA.valuation_le_one_iff _).1 (by rw [map_inv₀, hx, inv_one])
  rw [← h] at h1 h2
  have a1 := (OB.valuation_le_one_iff _).2 h1
  have a2 := (OB.valuation_le_one_iff _).2 h2
  rw [map_inv₀, map_inv₀] at a2
  have hne : OB.valuation (φ x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero φ).2 hx0
  exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 a2)

theorem unif_eq_of_comap {k : Type} [Field k] [Algebra k A] (φ : A →+* B) {V : HPlace k A}
    {OB : ValuationSubring B} (h : OB.comap φ = V.1) {x y : A} (hx : IsUnif V x)
    (hy : IsUnif V y) : OB.valuation (φ x) = OB.valuation (φ y) := by
  have hy0 : y ≠ 0 := fun h0 => Voc_unif_ne_zero V hy (by rw [h0, map_zero])
  have hxy : V.1.valuation (x / y) = 1 := by
    rw [map_div₀, ResidueDiscValues.unif_val_eq hx hy, div_self (Voc_unif_ne_zero V hy)]
  have := eq_one_of_comap φ h hxy
  rw [map_div₀, map_div₀, div_eq_one_iff_eq] at this
  · exact this
  · rw [Valuation.ne_zero_iff]; exact (map_ne_zero φ).2 hy0

end Gen

section Gen2
variable {A B : Type} [Field A] [Field B]

theorem le_of_comap (φ : A →+* B) {OA : ValuationSubring A} {OB : ValuationSubring B}
    (h : OB.comap φ = OA) {x y : A} (hy : y ≠ 0) (hxy : OA.valuation x ≤ OA.valuation y) :
    OB.valuation (φ x) ≤ OB.valuation (φ y) := by
  have h1 : OA.valuation (x / y) ≤ 1 := by
    rw [map_div₀]
    exact div_le_one_of_le₀ hxy zero_le
  have h2 : x / y ∈ OA := (OA.valuation_le_one_iff _).1 h1
  rw [← h] at h2
  have h3 := (OB.valuation_le_one_iff _).2 h2
  rw [map_div₀, map_div₀] at h3
  have hy' : 0 < OB.valuation (φ y) := zero_lt_iff.2 (by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero φ).2 hy)
  exact (div_le_one₀ hy').1 h3

end Gen2

end ValuationComapComparison
end G
end PadicSections
