import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.ProductStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

namespace GrdNineDTri

variable {L : Type} [Field L]

theorem fac {V : ValuationSubring L} {y b₁ b₂ : L} (hb₁ : b₁ ∈ V) (hb₂ : b₂ ∈ V)
    (h1 : ¬ V.valuation (y - b₁) < 1) (hy : y ≠ b₁) :
    V.valuation ((y - b₂) / (y - b₁)) ≤ 1 ∧
      (V.valuation (y - b₂) < 1 → V.valuation ((y - b₂) / (y - b₁)) < 1) := by
  have hne : y - b₁ ≠ 0 := sub_ne_zero.2 hy
  have hne' : V.valuation (y - b₁) ≠ 0 := (Valuation.ne_zero_iff _).2 hne
  by_cases hyV : y ∈ V
  · have hle : V.valuation (y - b₁) ≤ 1 := (V.valuation_le_one_iff _).2 (V.sub_mem hyV hb₁)
    have heq : V.valuation (y - b₁) = 1 := le_antisymm hle (not_lt.1 h1)
    have hle2 : V.valuation (y - b₂) ≤ 1 := (V.valuation_le_one_iff _).2 (V.sub_mem hyV hb₂)
    rw [map_div₀, heq, div_one]
    exact ⟨hle2, id⟩
  · have hy1 : 1 < V.valuation y := by
      rw [← not_le, V.valuation_le_one_iff]; exact hyV
    have e1 : V.valuation (y - b₁) = V.valuation y :=
      Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt ((V.valuation_le_one_iff _).2 hb₁) hy1)
    have e2 : V.valuation (y - b₂) = V.valuation y :=
      Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt ((V.valuation_le_one_iff _).2 hb₂) hy1)
    rw [map_div₀, e1, e2, div_self (by rw [← e1]; exact hne')]
    refine ⟨le_rfl, fun h => ?_⟩
    exact absurd (lt_trans h hy1) (lt_irrefl _)

theorem prod_lt {V : ValuationSubring L} (Y : Finset L) (f : L → L)
    (h : ∀ y ∈ Y, V.valuation (f y) ≤ 1) {y₁ : L} (hy₁ : y₁ ∈ Y) (h1 : V.valuation (f y₁) < 1) :
    V.valuation (∏ y ∈ Y, f y) < 1 := by
  rw [map_prod, ← Finset.mul_prod_erase Y _ hy₁]
  have hr : ∏ y ∈ Y.erase y₁, V.valuation (f y) ≤ 1 :=
    Finset.prod_le_one' (fun y hy => h y (Finset.mem_of_mem_erase hy))
  calc V.valuation (f y₁) * ∏ y ∈ Y.erase y₁, V.valuation (f y)
      ≤ V.valuation (f y₁) * 1 := mul_le_mul' le_rfl hr
    _ = V.valuation (f y₁) := mul_one _
    _ < 1 := h1

end GrdNineDTri

open GrdNineDTri in
theorem grdNineDTri_holds : MobiusProductTrichotomyIntegral := by
  intro k₁ L _ _ _ O Y β β' hβ hβ' hne hI V hV
  have hb : algebraMap k₁ L β ∈ V := hV.1 β hβ
  have hb' : algebraMap k₁ L β' ∈ V := hV.1 β' hβ'
  have hZ0 : mobiusRatioProduct Y β β' ≠ 0 := by
    rw [mobiusRatioProduct, Finset.prod_ne_zero_iff]
    intro y hy
    exact div_ne_zero (sub_ne_zero.2 (hne y hy).2) (sub_ne_zero.2 (hne y hy).1)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y₁, hy₁, h₁⟩
    refine ⟨hZ0, ?_⟩
    have hall : ∀ y ∈ Y, ¬ V.valuation (y - algebraMap k₁ L β') < 1 :=
      fun y hy h => hI V hV y₁ hy₁ y hy ⟨h₁, h⟩
    rw [mobiusRatioProduct, ← Finset.prod_inv_distrib]
    simp only [inv_div]
    exact prod_lt Y _ (fun y hy => (fac hb' hb (hall y hy) (hne y hy).2).1) hy₁
      ((fac hb' hb (hall y₁ hy₁) (hne y₁ hy₁).2).2 h₁)
  · intro hn
    have hall : ∀ y ∈ Y, ¬ V.valuation (y - algebraMap k₁ L β) < 1 :=
      fun y hy h => hn ⟨y, hy, h⟩
    rw [← V.valuation_le_one_iff, mobiusRatioProduct, map_prod]
    exact Finset.prod_le_one' (fun y hy => (fac hb hb' (hall y hy) (hne y hy).1).1)
  · rintro ⟨y₁, hy₁, h₁⟩
    have hall : ∀ y ∈ Y, ¬ V.valuation (y - algebraMap k₁ L β) < 1 :=
      fun y hy h => hI V hV y hy y₁ hy₁ ⟨h, h₁⟩
    rw [mobiusRatioProduct]
    exact prod_lt Y _ (fun y hy => (fac hb hb' (hall y hy) (hne y hy).1).1) hy₁
      ((fac hb hb' (hall y₁ hy₁) (hne y₁ hy₁).1).2 h₁)

end G
end PadicSections
