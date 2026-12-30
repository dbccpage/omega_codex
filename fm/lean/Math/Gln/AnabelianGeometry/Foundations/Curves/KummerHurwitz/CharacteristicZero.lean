import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.PositiveCharacteristic
import Gln.AnabelianGeometry.Foundations.Curves.Curves.FunctionFieldComparison.Hurwitz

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

theorem kummer_hurwitz_formula_charZero [CharZero k] (s : Finset (HPlace k F))
    (hs : ∀ P, P ∈ s ↔ ¬ (l : ℤ) ∣ D P) (g0 gE : ℕ) (hg0 : IsGenus k F (g0 : ℤ))
    (hgE : IsGenus k E (gE : ℤ)) :
    2 * (gE : ℤ) - 2 = l * (2 * (g0 : ℤ) - 2) + ((l : ℤ) - 1) * s.card := by
  classical
  obtain ⟨hfd, hrk⟩ := finrank_eq_prime_of_adjoin_root hl hf hy hadj
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : Algebra.IsSeparable F E := inferInstance
  obtain ⟨-, hUF, hDF, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, hUE, hDE, -, -, -, -⟩ := PadicSections.V.CBaseT_base k E hE
  set e := KummerRamificationIdx hl hy hadj (D := D)
  have hram : ∀ W : HPlace k E, ∃ V : HPlace k F, PadicSections.V.LiesOverWithRamificationIndex W V (e W) := by
    intro W
    refine ⟨KummerPlaceBelow hl.pos hy hadj W, rfl, fun t t' ht ht' => ?_⟩
    have ht0 : t ≠ 0 := PadicSections.V.ne_zero_of_isUnif₁₄ ht
    have hte : PadicSections.V.PlaceOrder₂ W (algebraMap F E t) = (e W : ℤ) := by
      rw [ord_algebraMap_eq_kummerRamificationIdx_mul hF hE hl hlk hf hy hadj hD W ht0, PadicSections.V.placeOrder_of_isUnif hUF hDF ht, mul_one]
    rw [PadicSections.V.valuation_eq_zpow_placeOrder₂ hUE hDE ((map_ne_zero _).2 ht0) W ht', hte, zpow_natCast]
  have hek : ∀ W : HPlace k E, ((e W : ℕ) : k) ≠ 0 := fun W => (one_le_kummerRamificationIdx hl hlk hy hadj W).2
  have hR := PadicSections.K.FunctionFieldComparison.hurwitz_formula_charZero PadicSections.V.CBaseT_base k F E hF hE g0 gE hg0 hgE e hram hek
  set TV := KummerPlacesAbove hF hE hl hlk hf hy hadj hD
  set A := ((0 : HDiv k F).support ∪ s).biUnion TV
  have hsupp : (Function.support fun W : HPlace k E => ((e W : ℤ) - 1)) ⊆ A := by
    intro W hW
    rw [Function.mem_support] at hW
    have hV : KummerPlaceBelow hl.pos hy hadj W ∈ s := by
      rw [hs]; intro h; apply hW; simp [e, KummerRamificationIdx, if_pos h]
    exact Finset.mem_biUnion.2 ⟨_, Finset.mem_union_right _ hV,
      (mem_kummerPlacesAbove_iff_kummerPlaceBelow_eq hF hE hl hlk hf hy hadj hD _ W).2 rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, hrk] at hR
  have hM := sum_pullback_add_kummerRamificationIdx_sub_one hF hE hl hlk hf hy hadj hD 0 s hs
  simp only [Finsupp.coe_zero, Pi.zero_apply, mul_zero, zero_add, Finset.sum_const_zero] at hM
  exact hR.trans (congrArg _ hM)

end

end G
end PadicSections
