import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.SplitPlaces

namespace PadicSections
namespace G

open B

section
variable {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field E] [Algebra F E]
  [Algebra k E] [IsScalarTower k F E]
variable (hF : IsFunField k F) (hE : IsFunField k E) {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) {f : F} (hf : ∀ b : F, b ^ l ≠ f) {y : E} (hy : y ^ l = algebraMap F E f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) {D : HDiv k F} (hD : IsDivOf k F f D)

include hF hE hl hlk hf hy hadj hD

theorem mem_kummerPlacesAbove_iff_liesOver (V : HPlace k F) (W : HPlace k E) :
    W ∈ KummerPlacesAbove hF hE hl hlk hf hy hadj hD V ↔ FunctionFieldPlaceLiesOver W V := by
  classical
  refine ⟨kummerPlacesAbove_over hF hE hl hlk hf hy hadj hD V W, fun hW => ?_⟩
  by_cases h : (l : ℤ) ∣ D V
  · exact mem_kummerPlacesAbove_of_dvd hF hE hl hlk hf hy hadj hD V h W hW
  · unfold KummerPlacesAbove
    rw [dif_neg h, Finset.mem_singleton]
    exact (unique_placeOver_and_order_eq_mul hF hE hl hlk hy hadj hD h).choose_spec.2.1 W hW

theorem card_kummerPlacesAbove (V : HPlace k F) :
    (KummerPlacesAbove hF hE hl hlk hf hy hadj hD V).card = if (l : ℤ) ∣ D V then l else 1 := by
  classical
  split_ifs with h
  · exact kummerPlacesAbove_card_unr hF hE hl hlk hf hy hadj hD V h
  · unfold KummerPlacesAbove
    rw [dif_neg h, Finset.card_singleton]

end

end G
end PadicSections
