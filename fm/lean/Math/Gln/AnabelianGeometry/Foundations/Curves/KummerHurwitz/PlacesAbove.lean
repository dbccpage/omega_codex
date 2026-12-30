import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.DivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.DegreeOfPoleDivisor
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

namespace PadicSections
namespace G

open B

section
variable {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field E] [Algebra F E]
  [Algebra k E] [IsScalarTower k F E]

noncomputable def KummerPlacesAbove (hF : IsFunField k F) (hE : IsFunField k E) {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) {f : F} (hf : ∀ b : F, b ^ l ≠ f) {y : E} (hy : y ^ l = algebraMap F E f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) {D : HDiv k F} (hD : IsDivOf k F f D)
    (V : HPlace k F) : Finset (HPlace k E) := by
  classical
  exact if h : (l : ℤ) ∣ D V then
    Finset.univ.image (exists_injective_placesOver_of_dvd hF hE hl hlk hf hy hadj hD V h).choose
  else {(unique_placeOver_and_order_eq_mul hF hE hl hlk hy hadj hD h).choose}

variable (hF : IsFunField k F) (hE : IsFunField k E) {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) {f : F} (hf : ∀ b : F, b ^ l ≠ f) {y : E} (hy : y ^ l = algebraMap F E f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) {D : HDiv k F} (hD : IsDivOf k F f D)

include hF hE hl hlk hf hy hadj hD

theorem kummerPlacesAbove_over (V : HPlace k F) :
    ∀ W ∈ KummerPlacesAbove hF hE hl hlk hf hy hadj hD V, FunctionFieldPlaceLiesOver W V := by
  classical
  intro W hW
  unfold KummerPlacesAbove at hW
  split_ifs at hW with h
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hW
    exact (exists_injective_placesOver_of_dvd hF hE hl hlk hf hy hadj hD V h).choose_spec.2 i
  · rw [Finset.mem_singleton] at hW
    subst hW
    exact (unique_placeOver_and_order_eq_mul hF hE hl hlk hy hadj hD h).choose_spec.1

theorem kummerPlacesAbove_card_unr (V : HPlace k F) (h : (l : ℤ) ∣ D V) :
    (KummerPlacesAbove hF hE hl hlk hf hy hadj hD V).card = l := by
  classical
  unfold KummerPlacesAbove
  rw [dif_pos h, Finset.card_image_of_injective _
    (exists_injective_placesOver_of_dvd hF hE hl hlk hf hy hadj hD V h).choose_spec.1, Finset.card_univ, Fintype.card_fin]

theorem kummerPlacesAbove_val (V : HPlace k F) {x : F} {Dx : HDiv k F} {DxE : HDiv k E}
    (hx : IsDivOf k F x Dx) (hxE : IsDivOf k E (algebraMap F E x) DxE) :
    ∑ W ∈ KummerPlacesAbove hF hE hl hlk hf hy hadj hD V, DivisorNegPart DxE W = l * DivisorNegPart Dx V := by
  classical
  by_cases h : (l : ℤ) ∣ D V
  · have hv : ∀ W ∈ KummerPlacesAbove hF hE hl hlk hf hy hadj hD V, DivisorNegPart DxE W = DivisorNegPart Dx V := by
      intro W hW
      rw [divisorNegPart_apply, divisorNegPart_apply,
        divisor_algebraMap_apply_eq_of_liesOver hF hE hl.pos hlk hy hadj hD h (kummerPlacesAbove_over hF hE hl hlk hf hy hadj hD V W hW) hx hxE]
    rw [Finset.sum_congr rfl hv, Finset.sum_const, kummerPlacesAbove_card_unr hF hE hl hlk hf hy hadj hD V h,
      nsmul_eq_mul]
  · unfold KummerPlacesAbove
    rw [dif_neg h, Finset.sum_singleton, divisorNegPart_apply, divisorNegPart_apply,
      (unique_placeOver_and_order_eq_mul hF hE hl hlk hy hadj hD h).choose_spec.2.2 hx hxE]
    have : (0 : ℤ) ≤ l := by positivity
    rcases le_or_gt 0 (Dx V) with h0 | h0
    · rw [max_eq_left (by nlinarith), max_eq_left (by linarith), mul_zero]
    · rw [max_eq_right (by nlinarith), max_eq_right (by linarith)]; ring

end

end G
end PadicSections
