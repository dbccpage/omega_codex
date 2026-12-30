import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Poles.PoleCount

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_lt_one_of_inv_not_mem₂ (Q : HPlace K F) {w : F} (hw : w⁻¹ ∉ Q.1) : Q.1.valuation w < 1 := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw (by rw [inv_zero]; exact Q.1.zero_mem)
  by_contra hle
  push_neg at hle
  have h1 : 1 < Q.1.valuation w⁻¹ := not_le.1 (mt (Q.1.valuation_le_one_iff _).1 hw)
  have h2 : Q.1.valuation w * Q.1.valuation w⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hw0, map_one]
  have h3 : 1 < Q.1.valuation w * Q.1.valuation w⁻¹ := h1.trans_le (le_mul_of_one_le_left' hle)
  rw [h2] at h3
  exact lt_irrefl _ h3

theorem not_valuation_inv_lt_one_of_mem (Q : HPlace K F) {x : F} (hx0 : x ≠ 0) (hx : x ∈ Q.1)
    (hlt : Q.1.valuation x⁻¹ < 1) : False := by
  have h1 : Q.1.valuation x ≤ 1 := (Q.1.valuation_le_one_iff _).2 hx
  have h2 : Q.1.valuation x * Q.1.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  have h3 : Q.1.valuation x * Q.1.valuation x⁻¹ < 1 := (mul_le_of_le_one_left' h1).trans_lt hlt
  rw [h2] at h3
  exact lt_irrefl _ h3

theorem coeff_unique_of_inv_combination_not_mem (Q : HPlace K F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ∈ Q.1 ∨ b ∈ Q.1) {c1 c2 : K}
    (h1 : (a⁻¹ + algebraMap K F c1 * b⁻¹)⁻¹ ∉ Q.1)
    (h2 : (a⁻¹ + algebraMap K F c2 * b⁻¹)⁻¹ ∉ Q.1) : c1 = c2 := by
  by_contra hne
  have hd : c2 - c1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have v1 := valuation_lt_one_of_inv_not_mem₂ Q h1
  have v2 := valuation_lt_one_of_inv_not_mem₂ Q h2
  have e1 : algebraMap K F (c2 - c1) * b⁻¹ =
      (a⁻¹ + algebraMap K F c2 * b⁻¹) - (a⁻¹ + algebraMap K F c1 * b⁻¹) := by
    rw [map_sub]; ring
  have hvb : Q.1.valuation b⁻¹ < 1 := by
    have h := Q.1.valuation.map_sub (a⁻¹ + algebraMap K F c2 * b⁻¹) (a⁻¹ + algebraMap K F c1 * b⁻¹)
    rw [← e1, map_mul, PadicSections.V.place_valuation_algebraMap_eq_one₂₆ Q hd, one_mul] at h
    exact h.trans_lt (max_lt v2 v1)
  have e2 : a⁻¹ = (a⁻¹ + algebraMap K F c1 * b⁻¹) - algebraMap K F c1 * b⁻¹ := by ring
  have hva : Q.1.valuation a⁻¹ < 1 := by
    have h := Q.1.valuation.map_sub (a⁻¹ + algebraMap K F c1 * b⁻¹) (algebraMap K F c1 * b⁻¹)
    rw [← e2] at h
    have hc : Q.1.valuation (algebraMap K F c1) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 c1)
    have h3 : Q.1.valuation (algebraMap K F c1 * b⁻¹) < 1 := by
      rw [map_mul]; exact (mul_le_of_le_one_left' hc).trans_lt hvb
    exact h.trans_lt (max_lt v1 h3)
  rcases hab with h | h
  · exact not_valuation_inv_lt_one_of_mem Q ha h hva
  · exact not_valuation_inv_lt_one_of_mem Q hb h hvb

theorem coeff_unique_of_inv_add_mul_inv_eq_zero {a b : F} (hb : b ≠ 0) {c1 c2 : K}
    (h1 : a⁻¹ + algebraMap K F c1 * b⁻¹ = 0) (h2 : a⁻¹ + algebraMap K F c2 * b⁻¹ = 0) :
    c1 = c2 := by
  have e : algebraMap K F (c2 - c1) * b⁻¹ = 0 := by
    rw [map_sub, sub_mul]
    linear_combination h2 - h1
  rcases mul_eq_zero.1 e with h | h
  · exact (sub_eq_zero.1 ((map_eq_zero_iff _ (algebraMap K F).injective).1 h)).symm
  · exact absurd (inv_eq_zero.1 h) hb

theorem combination_hypothesis_holds (g : ℤ) : HypComb g := by
  intro K F _ _ _ hK hF hG t a b ha hb
  classical
  have := hK
  obtain ⟨-, hunif, hdiv, -, -, hdeg, -⟩ := PadicSections.V.CBaseT_base K F hF
  have hPf : {Q : HPlace K F | t ∉ Q.1}.Finite := by
    by_cases ht : IsAlgebraic K t
    · have : {Q : HPlace K F | t ∉ Q.1} = ∅ := by
        ext Q; simp [mem_place_of_isAlgebraic₃ hF ht Q]
      rw [this]; exact Set.finite_empty
    · obtain ⟨E, hE⟩ := hdiv t (ne_zero_of_not_isAlgebraic ht)
      exact (Finset.finite_toSet _).subset (card_support_poleDiv_le_deg hunif hdeg hE).1
  let w : K → F := fun c => a⁻¹ + algebraMap K F c * b⁻¹
  let bad : Set K := {c | w c = 0} ∪
    ⋃ Q ∈ {Q : HPlace K F | t ∉ Q.1}, {c | (a ∈ Q.1 ∨ b ∈ Q.1) ∧ (w c)⁻¹ ∉ Q.1}
  have hfin : bad.Finite := by
    refine Set.Finite.union ?_ (Set.Finite.biUnion hPf fun Q _ => ?_)
    · apply Set.Subsingleton.finite
      intro c1 h1 c2 h2
      exact coeff_unique_of_inv_add_mul_inv_eq_zero hb h1 h2
    · apply Set.Subsingleton.finite
      rintro c1 ⟨hab, h1⟩ c2 ⟨-, h2⟩
      exact coeff_unique_of_inv_combination_not_mem Q ha hb hab h1 h2
  obtain ⟨c, hc⟩ := hfin.infinite_compl.nonempty
  refine ⟨c, fun h0 => hc (Or.inl h0), fun Q htQ hab => ?_⟩
  by_contra hQ
  exact hc (Or.inr (Set.mem_biUnion htQ ⟨hab, hQ⟩))

end UltralimitFunctionField
end G
end PadicSections
