import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.HurwitzStatementAlgebraic
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O PadicSections.V

theorem hDiv_deg_single_one {k E : Type} [Field k] [Field E] [Algebra k E] (hd1 : ∀ W : HPlace k E, W.deg = 1)
    (W : HPlace k E) : HDiv.deg (Finsupp.single W (1 : ℤ)) = 1 := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hd1]
  simp

theorem tameCover_affineLine_hurwitz_algebraic_holds : TameCoverAffineLineTrivialAlgebraic := by
  intro p hp k _ _ _ _ E _ _ _ _ _ _ hR
  have hK := ratFunc_isFunField k
  have hE : IsFunField k E := isFunField_of_finiteDimensional₅ hK
  obtain ⟨⟨gE, hgE⟩, hUE, hDE, -, hinfE, hd1, -⟩ := PadicSections.V.CBaseT_base k E hE
  have hDIE : PadicSections.Z.DerivIntegralOfIntegralOn k E := PadicSections.Y.derivIntegralOfIntegral_holds p k E hp hE
  have hDtE : PadicSections.Z.DUniformizerNeZeroOn k E := PadicSections.Y.uniformizer_differential_ne_zero_universe_zero p k E hp hE
  have hSpE : PadicSections.Z.FormsSpannedByDUniformizerOn k E := PadicSections.Z.formsSpannedByDUniformizerImplication_holds.{0} p (PadicSections.K.frobenius_uniformizerPowersSpan_holds p) k E hp hE
  obtain ⟨KE, ωE, hωE0, hωE, hdegE, -⟩ := PadicSections.V.riemannRoch_form_divisor k E hE gE hgE
  have hZE : FormDivIs ωE KE := fun E' => (hωE E').trans neg_le_iff_add_nonneg'
  set z := algebraMap (RatFunc k) E RatFunc.X with hzdef
  have hz0 : z ≠ 0 := (map_ne_zero _).2 RatFunc.X_ne_zero
  obtain ⟨c, hc⟩ := PadicSections.G.formsOneDimensional_holds p k E hp hE ωE hωE0 (dd (k := k) z)
  obtain ⟨Dz, hDz⟩ := hDE z hz0
  set P := DivisorNegPart Dz with hPdef
  choose Vf ef hRf using hR
  have key : ∀ W : HPlace k E, c ≠ 0 ∧
      PlaceOrder₂ W c = (-P W - (if P W = 0 then 0 else 1)) - KE W := by
    intro W
    obtain ⟨s, hs⟩ := hUE W
    obtain ⟨w, hw⟩ := hSpE W s hs ωE
    have hw0 : w ≠ 0 := by rintro rfl; exact hωE0 (by rw [hw, zero_smul])
    have hwo := BOrdRegOutB_ord hUE hDE hDIE hDtE hZE hs hw hw0
    obtain ⟨h, hh0, hdz, hho⟩ := hhpFinHurLoc_key p hp hE (hRf W).1 (hRf W).2.1 (hRf W).2.2 hs
    have hcw : dd (k := k) z = (c * w) • dd (k := k) s := by rw [hc, hw, smul_smul]
    have heq := BOrdRegOutA_coef (hDtE W s hs) hcw hdz
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_mul] at heq; exact hh0 heq.symm
    refine ⟨hc0, ?_⟩
    have h1 := congrArg (PlaceOrder₂ W) heq
    rw [placeOrder_mul₂ hUE hDE hc0 hw0, hwo, hho] at h1
    have hPW := divisorNegPart_X_apply_eq_ite hE (hRf W).1 hDz
    rw [← hPdef] at hPW
    by_cases hinf : 1 < (Vf W).1.valuation (RatFunc.X : RatFunc k)
    · rw [if_pos hinf] at h1 hPW
      have he1 := one_le_ramificationIndex_ratFunc hUE hDE (hRf W).1 (isUnif_inv_X_of_one_lt_valuation (Vf W) hinf)
      rw [hPW, if_neg (by omega)]
      omega
    · rw [if_neg hinf] at h1 hPW
      rw [hPW, if_pos rfl]
      omega
  obtain ⟨W1⟩ := (@Infinite.nonempty _ hinfE)
  have hc0 := (key W1).1
  obtain ⟨Dc, hDc⟩ := hDE c hc0
  have h0 : HDiv.deg Dc = 0 := PadicSections.K.deg_principal_eq_zero k E hE Dc ⟨c, hc0, hDc⟩
  set S := P.support
  set Q : HDiv k E := ∑ W ∈ S, Finsupp.single W (1 : ℤ) with hQdef
  have hQ : ∀ W, Q W = if P W = 0 then 0 else 1 := by
    intro W
    rw [hQdef, Finsupp.finsetSum_apply]
    by_cases hW : P W = 0
    · have hWS : W ∉ S := by rw [Finsupp.mem_support_iff]; exact not_not.2 hW
      rw [if_pos hW]
      exact Finset.sum_eq_zero fun x hx => Finsupp.single_eq_of_ne (by rintro rfl; exact hWS hx)
    · have hWS : W ∈ S := Finsupp.mem_support_iff.2 hW
      rw [if_neg hW, Finset.sum_eq_single_of_mem (f := fun i => (Finsupp.single i (1 : ℤ)) W) W hWS
        (fun x _ hx => by simp [Finsupp.single_apply, hx])]
      simp
  have hDceq : Dc = -P - Q - KE := by
    ext W
    rw [← placeOrder_eq_of_isDivOf hUE hDc W, (key W).2]
    simp only [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply, hQ W]
  have hdQ : HDiv.deg Q = S.card := by
    show degHom k E Q = _
    rw [hQdef, map_sum]
    have : ∀ W ∈ S, degHom k E (Finsupp.single W (1 : ℤ)) = 1 := fun W _ => hDiv_deg_single_one hd1 W
    rw [Finset.sum_congr rfl this]
    simp
  have hlin : HDiv.deg Dc = -HDiv.deg P - HDiv.deg Q - HDiv.deg KE := by
    rw [hDceq]
    show degHom k E (-P - Q - KE) = _
    rw [map_sub, map_sub, map_neg]
    rfl
  have hdP := deg_divisorNegPart_X_eq_finrank hE hDz
  rw [← hPdef] at hdP
  have hS : 0 < S.card := by
    rw [Finset.card_pos]
    obtain ⟨W, hW⟩ := Finsupp.ne_iff.1 (divisorNegPart_X_ne_zero hE hDz)
    exact ⟨W, Finsupp.mem_support_iff.2 hW⟩
  have hn : 0 < Module.finrank (RatFunc k) E := Module.finrank_pos
  rw [h0, hdQ, hdP, hdegE] at hlin
  omega

end G
end PadicSections
