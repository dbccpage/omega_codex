import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPushforward.InvariantPointConstant
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.EffectiveDegreeZero
import Gln.AnabelianGeometry.Foundations.Heights.FunctionFields.BezoutCount
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunctionFibres.FibreProductLemmas
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace LtL_E2_G
open LtL_E2_A LtL_E2_B LtL_E2_C LtL_E2_D LtL_E2_E LtL_E2_F
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem exp_zero {W : HPlace K L} {s : L} (hs : IsUnif W s) {k : ℤ} (h : W.1.valuation s ^ k = 1) : k = 0 := by
  have p : 0 < W.1.valuation s := zero_lt_iff.2 (valuation_ne_zero_of_isUnif₄ hs)
  have h1 : 0 ≤ k := (zpow_le_one_iff_right_of_lt_one₀ p hs.1).1 h.le
  have h2 : ¬ 0 < k := fun hk => by
    have := (zpow_lt_one_iff_right_of_lt_one₀ p hs.1).2 hk
    rw [h] at this; exact lt_irrefl _ this
  omega

theorem filt_nonneg {g : L} {D : HDiv K L} (hD : IsDivOf K L g D) (hun : ∀ W : HPlace K L, ∃ s, IsUnif W s) (W : HPlace K L) :
    0 ≤ (D.filter fun W => W.1.valuation g < 1) W := by
  rw [Finsupp.filter_apply]
  split_ifs with hW
  · obtain ⟨s, hs⟩ := hun W
    have p : 0 < W.1.valuation s := zero_lt_iff.2 (valuation_ne_zero_of_isUnif₄ hs)
    rw [hD W s hs, zpow_lt_one_iff_right_of_lt_one₀ p hs.1] at hW
    exact hW.le
  · exact le_refl 0

theorem deg_zero (hdeg : ∀ W : HPlace K L, W.deg = 1) {D : HDiv K L} (hn : ∀ W, 0 ≤ D W) (h : HDiv.deg D = 0) : D = 0 := by
  unfold HDiv.deg Finsupp.sum at h
  simp only [hdeg, Nat.cast_one, mul_one] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun W _ => hn W)] at h
  ext W
  by_contra hW
  exact hW (h W (Finsupp.mem_support_iff.2 hW))

end LtL_E2_G
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace LtL_E2_G
open LtL_E2_A LtL_E2_B LtL_E2_C LtL_E2_D LtL_E2_E LtL_E2_F
variable {K L : Type} [Field K] [Field L] [Algebra K L] (a : K)

theorem ab [IsAlgClosed K] (hE1 : E1) (hFi : H.FibreEqSumConjugates) (hIz : H.PointMapFibreStatement) (hF : IsFunField K L) (ha : IsLegendreParameter a) (u : PtL a L)
    (D : HDiv K L) (hDp : D ∈ Prin K L) : sv a u D = 0 := by
  have hB := PadicSections.V.CBaseT_base K L hF
  have hun : ∀ W : HPlace K L, ∃ s, IsUnif W s := hB.2.1
  have hdeg : ∀ W : HPlace K L, W.deg = 1 := hB.2.2.2.2.2.1
  obtain ⟨h, hh0, hD⟩ := id hDp
  by_cases hc : h ∈ Set.range (algebraMap K L)
  · obtain ⟨c, rfl⟩ := hc
    have hc0 : c ≠ 0 := by rintro rfl; simp at hh0
    have hD0 : D = 0 := by
      ext W
      obtain ⟨s, hs⟩ := hun W
      have := hD W s hs
      rw [cst_one W hc0] at this
      exact exp_zero hs this.symm
    rw [hD0, map_zero]
  have htr : Transcendental K h := fun halg => hc (hF.2.2 h halg)
  let F := IntermediateField.adjoin K {h}
  have hFF : IsFunField K F := MarkedLineValuations.isFunField_adjoin_transcendental₂ hF.2.2 htr
  have ht : IntermediateField.adjoin K {IntermediateField.AdjoinSimple.gen K h} = ⊤ := adjoin_adjoinSimple_gen_eq_top h
  obtain ⟨N, _, _, n, r, j, σ, hN, hc', hperm, hfix, exists_place_above₆⟩ := hFi K F L F.val hFF hF
  have hwc : ¬ IsNonconstantPoint a (∑ i, H.mp a (σ i) u) := w_const a hIz hFF _ ht hN ha j r hfix _
    (fun g hg => by obtain ⟨π, hπ⟩ := hperm g hg; exact w_fix a hIz hN ha σ g π hπ u)
  unfold IsNonconstantPoint at hwc
  rw [not_not] at hwc
  obtain ⟨P, hP⟩ := hwc
  have hvw : ∀ U : HPlace K N, vp a (∑ i, H.mp a (σ i) u) U = P := fun U => by rw [← hP]; exact pointValue_constPoint a U P
  have hi0 : h⁻¹ ≠ 0 := inv_ne_zero hh0
  have hhF : h ∈ F := IntermediateField.mem_adjoin_simple_self K h
  have hiF : h⁻¹ ∈ F := inv_mem hhF
  have hFi' : F ≤ IntermediateField.adjoin K {h⁻¹} := by
    rw [IntermediateField.adjoin_simple_le_iff]
    have := inv_mem (IntermediateField.mem_adjoin_simple_self K h⁻¹)
    rwa [inv_inv] at this
  have hDi : IsDivOf K L h⁻¹ (-D) := fun V t ht => by rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]
  have hsplit : D = D.filter (fun W => W.1.valuation h < 1) - (-D).filter (fun W => W.1.valuation h⁻¹ < 1) := by
    ext W
    rw [Finsupp.sub_apply, Finsupp.filter_apply, Finsupp.filter_apply, Finsupp.neg_apply]
    obtain ⟨s, hs⟩ := hun W
    have hv := hD W s hs
    have p0 : 0 < W.1.valuation h := zero_lt_iff.2 (by simpa using hh0)
    have hvi : W.1.valuation h⁻¹ = (W.1.valuation h)⁻¹ := map_inv₀ _ _
    rw [hvi]
    split_ifs with h1 h2 h2
    · exact absurd h2 (not_lt.2 ((one_le_inv₀ p0).2 h1.le))
    · rw [sub_zero]
    · rw [zero_sub, neg_neg]
    · have e1 : W.1.valuation h = 1 := le_antisymm ((one_le_inv₀ p0).1 (not_lt.1 h2)) (not_lt.1 h1)
      rw [e1] at hv
      rw [exp_zero hs hv.symm, sub_zero]
  have hn0 := filt_nonneg hD hun
  have hnm := filt_nonneg hDi hun
  have hdeg0 : HDiv.deg D = 0 := ZarhinThetaJacobians.principalDivisorDegreeZero_holds₃ K L hF D hDp
  have hdd : HDiv.deg (D.filter (fun W => W.1.valuation h < 1)) = HDiv.deg ((-D).filter (fun W => W.1.valuation h⁻¹ < 1)) := by
    have e : HDiv.deg D = HDiv.deg (D.filter (fun W => W.1.valuation h < 1)) - HDiv.deg ((-D).filter (fun W => W.1.valuation h⁻¹ < 1)) := by
      conv_lhs => rw [hsplit]
      exact map_sub (degHom K L) _ _
    rw [hdeg0] at e
    linarith
  have hdz : HDiv.deg (0 : HDiv K L) = 0 := by simp [HDiv.deg]
  rw [hsplit, map_sub]
  by_cases hD0 : D.filter (fun W => W.1.valuation h < 1) = 0
  · have hDm : (-D).filter (fun W => W.1.valuation h⁻¹ < 1) = 0 := deg_zero hdeg hnm (by rw [← hdd, hD0, hdz])
    rw [hD0, hDm, map_zero, sub_self]
  have hDm : (-D).filter (fun W => W.1.valuation h⁻¹ < 1) ≠ 0 := fun hDm => hD0 (deg_zero hdeg hn0 (by rw [hdd, hDm, hdz]))
  obtain ⟨W0, hW0⟩ := Finsupp.ne_iff.1 hD0
  obtain ⟨W1, hW1⟩ := Finsupp.ne_iff.1 hDm
  have hW0' : W0.1.valuation h < 1 := by
    by_contra hc2; apply hW0; rw [Finsupp.zero_apply]; exact Finsupp.filter_apply_neg _ _ hc2
  have hW1' : W1.1.valuation h⁻¹ < 1 := by
    by_contra hc2; apply hW1; rw [Finsupp.zero_apply]; exact Finsupp.filter_apply_neg _ _ hc2
  obtain ⟨U, hU⟩ := fib_sum a F hE1 hIz hF ha hN j σ hc' exists_place_above₆ _ _ (pu_single_filter_valuation_lt_one F hh0 le_rfl hhF hD W0 hW0') u
  obtain ⟨U', hU'⟩ := fib_sum a F hE1 hIz hF ha hN j σ hc' exists_place_above₆ _ _ (pu_single_filter_valuation_lt_one F hi0 hFi' hiF hDi W1 hW1') u
  rw [hU, hU', hvw, hvw, sub_self]

end LtL_E2_G

theorem E2_of (hE1 : E1) (hFi : H.FibreEqSumConjugates) (hIz : H.PointMapFibreStatement) : E2 := by
  intro K L _ _ _ _ a hF ha u
  exact LtL_E2_B.E2_of_ab a hE1 hIz hF ha (fun v D hD => LtL_E2_G.ab a hE1 hFi hIz hF ha v D hD) u

end PadicSections.G.LocalCurveModels
