import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PoleOrders.RegularOffPlace
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNormalForm.BasePoints
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.DegreeBound

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem exists_hasPoleOrderAt [IsAlgClosed k] (hF : IsFunField k L) (c : HPlace k L) {z : L} (hz : z ≠ 0) :
    ∃ N : ℤ, HasPoleOrderAt c z N := by
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base k L hF).2.2.1 z hz
  exact ⟨-(D c), fun u hu => by rw [neg_neg]; exact hD c u hu⟩

theorem hasPoleOrderAt_unique (hF : IsFunField k L) {c : HPlace k L} {z : L} {N N' : ℤ}
    (h : HasPoleOrderAt c z N) (h' : HasPoleOrderAt c z N') : N = N' := by
  obtain ⟨u, hu⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF c
  have e := (h u hu).symm.trans (h' u hu)
  have hanti := zpow_right_strictAnti₀ (zero_lt_iff.2 (uniformizer_valuation_ne_zero hu)) hu.1
  have := hanti.injective e
  omega

theorem mem_riemannRochSpace_of_poleOrder_le {c : HPlace k L} {z : L} {N j : ℤ} (hzA : z ∈ regularOffPlace c) (hz : HasPoleOrderAt c z N)
    (hNj : N ≤ j) : z ∈ LSp (placeMultipleDivisor c j) := by
  apply Submodule.subset_span
  intro V w hw
  by_cases hV : V = c
  · subst hV
    rw [hz w hw, placeMultipleDivisor_apply_self,
      zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (uniformizer_valuation_ne_zero hw)) hw.1]
    omega
  · rw [placeMultipleDivisor_apply_of_ne j hV, neg_zero, zpow_zero, ValuationSubring.valuation_le_one_iff]
    exact hzA V hV

theorem regular_and_poleOrder_le_of_mem_riemannRochSpace (hF : IsFunField k L) {c : HPlace k L} {z : L} {j : ℤ}
    (hzL : z ∈ LSp (placeMultipleDivisor c j)) : z ∈ regularOffPlace c ∧ ∀ N : ℤ, HasPoleOrderAt c z N → N ≤ j := by
  have hI := PadicSections.K.inL_of_mem_LSp hzL
  refine ⟨mem_regularOff_of_valuation_le hF c (placeMultipleDivisor c j) z (fun P hP => placeMultipleDivisor_apply_of_ne j hP)
    (fun V w _ hw => hI V w hw), fun N hN => ?_⟩
  obtain ⟨u, hu⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF c
  have := hI c u hu
  rw [hN u hu, placeMultipleDivisor_apply_self,
    zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (uniformizer_valuation_ne_zero hu)) hu.1] at this
  omega

theorem poleOrder_nonneg_of_mem_regularOffPlace [IsAlgClosed k] (hF : IsFunField k L) {c : HPlace k L} {z : L} {N : ℤ}
    (hzA : z ∈ regularOffPlace c) (hz0 : z ≠ 0) (hN : HasPoleOrderAt c z N) : 0 ≤ N := by
  by_contra h
  have hL := mem_riemannRochSpace_of_poleOrder_le hzA hN (show N ≤ -1 by omega)
  have hdeg : HDiv.deg (placeMultipleDivisor c (-1)) < 0 := by
    unfold placeMultipleDivisor; rw [divisor_deg_single₂ hF]; norm_num
  rw [riemannRochSpace_eq_bot_of_deg_neg hF hdeg] at hL
  exact hz0 ((Submodule.mem_bot k).1 hL)

theorem exists_sub_mul_poleOrder_lt [IsAlgClosed k] (hF : IsFunField k L) {c : HPlace k L} {z w : L} {N : ℤ}
    (hz : HasPoleOrderAt c z N) (hw : HasPoleOrderAt c w N) (hw0 : w ≠ 0) :
    ∃ a : k, z - algebraMap k L a * w = 0 ∨
      ∃ M : ℤ, HasPoleOrderAt c (z - algebraMap k L a * w) M ∧ M < N := by
  obtain ⟨u, hu⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF c
  have hq0 := uniformizer_valuation_ne_zero hu
  have hvw : c.1.valuation w ≠ 0 := by simpa using hw0
  have h1 : c.1.valuation (z / w) = 1 := by
    rw [map_div₀, hz u hu, hw u hu, div_self (zpow_ne_zero _ hq0)]
  have hmem : z / w ∈ c.1 := by rw [← ValuationSubring.valuation_le_one_iff, h1]
  obtain ⟨a, ha⟩ := PadicSections.V.CPDeg1_value hF c hmem
  refine ⟨a, ?_⟩
  by_cases h0 : z - algebraMap k L a * w = 0
  · exact Or.inl h0
  right
  obtain ⟨M, hM⟩ := exists_hasPoleOrderAt hF c h0
  refine ⟨M, hM, ?_⟩
  have heq : z - algebraMap k L a * w = (z / w - algebraMap k L a) * w := by
    rw [sub_mul, div_mul_cancel₀ z hw0]
  have hlt : c.1.valuation (z - algebraMap k L a * w) < c.1.valuation w := by
    rw [heq, map_mul]
    calc _ < 1 * c.1.valuation w := mul_lt_mul_of_pos_right ha (zero_lt_iff.2 hvw)
      _ = _ := one_mul _
  rw [hM u hu, hw u hu, zpow_lt_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 hq0) hu.1] at hlt
  omega

end G
end PadicSections
