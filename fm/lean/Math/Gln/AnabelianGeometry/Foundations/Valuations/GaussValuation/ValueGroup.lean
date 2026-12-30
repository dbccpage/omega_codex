import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.ValueFiniteness

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem GrdNineCDivVal_field {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (z : L) (W : ValuationSubring L) (hW : GrdGauss O z W) (x : L)
    (hx : x ∈ IntermediateField.adjoin k₁ ({z} : Set L)) :
    ∃ e : k₁, W.valuation x = W.valuation (algebraMap k₁ L e) := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k₁ x).1 hx
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr]⟩
  by_cases hs : aeval z s = 0
  · exact ⟨0, by simp [hs]⟩
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨c, hc, hc1, hc2⟩ := exists_content_normalize_coeff_valuation_one O r hr
  obtain ⟨d, hd, hd1, hd2⟩ := exists_content_normalize_coeff_valuation_one O s hs0
  have ur := hW.2 _ hc1 hc2
  have us := hW.2 _ hd1 hd2
  have ha : algebraMap k₁ L c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have hb : algebraMap k₁ L d ≠ 0 := (_root_.map_ne_zero _).2 hd
  have e : aeval z r / aeval z s = algebraMap k₁ L (c / d) *
      (aeval z (C c⁻¹ * r) / aeval z (C d⁻¹ * s)) := by
    simp only [map_mul, aeval_C, map_div₀, map_inv₀]
    field_simp
  refine ⟨c / d, ?_⟩
  rw [e, map_mul, map_div₀ W.valuation (aeval z (C c⁻¹ * r)), ur, us, div_one, mul_one]

theorem GrdNineCDivVal_root {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] [IsAlgClosed k₁]
    (W : ValuationSubring L) (t : W.ValueGroup) (a b : k₁) (hb : b ≠ 0) (i j : ℕ) (hij : i < j)
    (h : W.valuation (algebraMap k₁ L a) * t ^ i = W.valuation (algebraMap k₁ L b) * t ^ j)
    (ht : t ≠ 0) : ∃ β : k₁, t = W.valuation (algebraMap k₁ L β) := by
  have hm : 0 < j - i := Nat.sub_pos_of_lt hij
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) hm
  refine ⟨β, ?_⟩
  have hbv : W.valuation (algebraMap k₁ L b) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact (_root_.map_ne_zero _).2 hb
  have hti : t ^ i ≠ 0 := pow_ne_zero _ ht
  have key : t ^ (j - i) = W.valuation (algebraMap k₁ L β) ^ (j - i) := by
    rw [← map_pow, ← map_pow, hβ, map_div₀, map_div₀]
    have hj : t ^ j = t ^ i * t ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [hj] at h
    field_simp
    have h' : (t ^ (j - i) * W.valuation (algebraMap k₁ L b)) * t ^ i =
        W.valuation (algebraMap k₁ L a) * t ^ i := by rw [h]; ac_rfl
    exact mul_right_cancel₀ hti h'
  exact (pow_left_inj₀ (zero_le) (zero_le) hm.ne').1 key

end G
end PadicSections
