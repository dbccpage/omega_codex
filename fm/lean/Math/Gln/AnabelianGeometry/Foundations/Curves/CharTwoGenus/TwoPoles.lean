import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.PoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.CharTwoGenus.DenominatorRoot

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {K Y : Type} [Field K] [Field Y] [Algebra K Y]

def IsKloostermanPolePair (K : Type) {Y : Type} [Field K] [Field Y] [Algebra K Y] (z y : Y)
    (P0 Pi : HPlace K Y) : Prop :=
  P0 ≠ Pi ∧ z ∉ Pi.1 ∧ (∀ V : HPlace K Y, V ≠ Pi → z ∈ V.1) ∧ z⁻¹ ∉ P0.1 ∧
    (∀ V : HPlace K Y, V ≠ P0 → z⁻¹ ∈ V.1) ∧
    (∀ t : Y, IsUnif Pi t → Pi.1.valuation z = Pi.1.valuation t ^ (-2 : ℤ) ∧
      Pi.1.valuation y = Pi.1.valuation t ^ (-21 : ℤ)) ∧
    (∀ t : Y, IsUnif P0 t → P0.1.valuation z = P0.1.valuation t ^ (2 : ℤ) ∧
      P0.1.valuation y = P0.1.valuation t ^ (-21 : ℤ))

theorem kloosterman_finrank_two_and_exists_polePair [IsAlgClosed K] {a : K} (ha : a ≠ 0) {z y : Y} (hz : Transcendental K z)
    (hy : y ^ 2 + y = z ^ 21 + (algebraMap K Y a / z) ^ 21)
    (hgen : ∀ b : Y, b ∈ IntermediateField.adjoin K ({z, y} : Set Y)) :
    Module.finrank (IntermediateField.adjoin K ({z} : Set Y)) Y = 2 ∧
      ∃ P0 Pi : HPlace K Y, IsKloostermanPolePair K z y P0 Pi := by
  obtain ⟨hrk, Pi, hzPi, hzoff, hvPi⟩ := kloosterman_exists_unique_pole hz hy hgen
  have hz0 : z ≠ 0 := by rintro rfl; exact hz isAlgebraic_zero
  have ha0 : algebraMap K Y a ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap K Y).injective]; exact ha
  set w := algebraMap K Y a / z with hw
  have hw0 : w ≠ 0 := div_ne_zero ha0 hz0
  have hzw : z = algebraMap K Y a / w := by rw [hw, div_div_cancel₀ ha0]
  have hwt : Transcendental K w := by
    intro h
    apply hz
    have h1 : IsAlgebraic K w⁻¹ := IsAlgebraic.inv_iff.2 h
    have := ((isIntegral_algebraMap (R := K) (x := a)).mul h1.isIntegral).isAlgebraic
    rw [hzw, div_eq_mul_inv]; exact this
  have hyw : y ^ 2 + y = w ^ 21 + (algebraMap K Y a / w) ^ 21 := by
    rw [← hzw, hy, add_comm]
  have hgenw : ∀ b : Y, b ∈ IntermediateField.adjoin K ({w, y} : Set Y) := by
    have hle : IntermediateField.adjoin K ({z, y} : Set Y) ≤
        IntermediateField.adjoin K ({w, y} : Set Y) := by
      rw [IntermediateField.adjoin_le_iff]
      intro b hb
      rcases hb with rfl | hb
      · rw [hzw]
        exact div_mem (IntermediateField.algebraMap_mem _ a)
          (IntermediateField.subset_adjoin K _ (Set.mem_insert w _))
      · rw [Set.mem_singleton_iff] at hb
        rw [hb]
        exact IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem w rfl)
    exact fun b => hle (hgen b)
  obtain ⟨-, P0, hwP0, hwoff, hvP0⟩ := kloosterman_exists_unique_pole hwt hyw hgenw
  have hwinv : z⁻¹ = algebraMap K Y a⁻¹ * w := by
    rw [hw, map_inv₀, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
  have hwz : w = algebraMap K Y a * z⁻¹ := by rw [hw, div_eq_mul_inv]
  have hzi0 : z⁻¹ ∉ P0.1 := by
    intro h; apply hwP0; rw [hwz]; exact P0.1.mul_mem _ _ (P0.2.1 a) h
  have hzioff : ∀ V : HPlace K Y, V ≠ P0 → z⁻¹ ∈ V.1 := by
    intro V hV; rw [hwinv]; exact V.1.mul_mem _ _ (V.2.1 _) (hwoff V hV)
  have hziPi : z⁻¹ ∈ Pi.1 := by
    have h1 : 1 < Pi.1.valuation z := by
      rw [← not_le, Pi.1.valuation_le_one_iff]; exact hzPi
    rw [← Pi.1.valuation_le_one_iff, map_inv₀]
    exact (inv_lt_one₀ (lt_trans zero_lt_one h1)).2 h1 |>.le
  have hne : P0 ≠ Pi := by
    rintro rfl; exact hzi0 hziPi
  refine ⟨hrk, P0, Pi, hne, hzPi, hzoff, hzi0, hzioff, hvPi, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hvP0 t ht
  refine ⟨?_, h2⟩
  rw [hzw, map_div₀, h1, place_valuation_const_eq_one P0 ha]
  rw [one_div, ← zpow_neg, neg_neg]

end G
end PadicSections
