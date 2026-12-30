import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.RamificationIndices

namespace PadicSections
namespace G

open B

section
variable {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field E] [Algebra F E]
  [Algebra k E] [IsScalarTower k F E]
variable (hF : IsFunField k F) (hE : IsFunField k E) {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) {f : F} (hf : ∀ b : F, b ^ l ≠ f) {y : E} (hy : y ^ l = algebraMap F E f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) {D : HDiv k F} (hD : IsDivOf k F f D)

noncomputable def KummerRamificationIdx (W : HPlace k E) : ℕ := by
  classical
  exact if (l : ℤ) ∣ D (KummerPlaceBelow hl.pos hy hadj W) then 1 else l

include hF hE hl hlk hf hy hadj hD

theorem ord_algebraMap_eq_kummerRamificationIdx_mul (W : HPlace k E) {x : F} (hx0 : x ≠ 0) :
    PadicSections.V.PlaceOrder₂ W (algebraMap F E x) =
      (KummerRamificationIdx hl hy hadj (D := D) W : ℤ) * PadicSections.V.PlaceOrder₂ (KummerPlaceBelow hl.pos hy hadj W) x := by
  classical
  obtain ⟨-, hUF, hDF, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, hUE, hDE, -, -, -, -⟩ := PadicSections.V.CBaseT_base k E hE
  obtain ⟨Dx, hx⟩ := hDF x hx0
  obtain ⟨DxE, hxE⟩ := hDE (algebraMap F E x) ((map_ne_zero _).2 hx0)
  rw [PadicSections.V.placeOrder_eq_of_isDivOf hUE hxE, PadicSections.V.placeOrder_eq_of_isDivOf hUF hx]
  set V := KummerPlaceBelow hl.pos hy hadj W
  unfold KummerRamificationIdx
  split_ifs with h
  · rw [Nat.cast_one, one_mul]
    exact divisor_algebraMap_apply_eq_of_liesOver hF hE hl.pos hlk hy hadj hD h (kummerPlaceBelow_over hl.pos hy hadj W) hx hxE
  · obtain ⟨W0, -, huq, hv⟩ := unique_placeOver_and_order_eq_mul hF hE hl hlk hy hadj hD h
    rw [huq W (kummerPlaceBelow_over hl.pos hy hadj W)]
    exact hv hx hxE

theorem mem_kummerPlacesAbove_iff_kummerPlaceBelow_eq (V : HPlace k F) (W : HPlace k E) :
    W ∈ KummerPlacesAbove hF hE hl hlk hf hy hadj hD V ↔ KummerPlaceBelow hl.pos hy hadj W = V := by
  rw [mem_kummerPlacesAbove_iff_liesOver hF hE hl hlk hf hy hadj hD]
  exact ⟨fun h => placeLiesOver_unique_below (kummerPlaceBelow_over hl.pos hy hadj W) h,
    fun h => h ▸ kummerPlaceBelow_over hl.pos hy hadj W⟩

theorem sum_kummerRamificationIdx (V : HPlace k F) :
    ∑ W ∈ KummerPlacesAbove hF hE hl hlk hf hy hadj hD V, (KummerRamificationIdx hl hy hadj (D := D) W : ℤ) = l := by
  classical
  have hb : ∀ W ∈ KummerPlacesAbove hF hE hl hlk hf hy hadj hD V, KummerPlaceBelow hl.pos hy hadj W = V :=
    fun W hW => (mem_kummerPlacesAbove_iff_kummerPlaceBelow_eq hF hE hl hlk hf hy hadj hD V W).1 hW
  by_cases h : (l : ℤ) ∣ D V
  · have he : ∀ W ∈ KummerPlacesAbove hF hE hl hlk hf hy hadj hD V,
        (KummerRamificationIdx hl hy hadj (D := D) W : ℤ) = 1 := by
      intro W hW; unfold KummerRamificationIdx; rw [hb W hW, if_pos h, Nat.cast_one]
    rw [Finset.sum_congr rfl he, Finset.sum_const, kummerPlacesAbove_card_unr hF hE hl hlk hf hy hadj hD V h,
      nsmul_eq_mul, mul_one]
  · have hc := card_kummerPlacesAbove hF hE hl hlk hf hy hadj hD V
    rw [if_neg h] at hc
    obtain ⟨W0, hW0⟩ := Finset.card_eq_one.1 hc
    rw [hW0, Finset.sum_singleton]
    have := hb W0 (by rw [hW0]; exact Finset.mem_singleton_self _)
    unfold KummerRamificationIdx; rw [this, if_neg h]

end

end G
end PadicSections
