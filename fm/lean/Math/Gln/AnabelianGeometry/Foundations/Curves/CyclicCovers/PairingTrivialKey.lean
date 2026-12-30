import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerTransfer.PairingDefsKey
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.PrimeLevel
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.NormDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.RootDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.FreeAction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairing.DivisorValues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

noncomputable section

namespace PadicSections
namespace G

open B V

theorem key_cyclicCover_pairing_div_trivial : CyclicCoverNormDivisorPairing := by
  intro k F F' _ _ _ _ _ _ _ _ l f0 D0 c hstd h D1 n hh hD1 hn
  classical
  obtain ⟨hF, hF', hl, hlk, hf0, hfD⟩ := hstd
  have hstd : PadicSections.K.ClPerf_Std k F F' l f0 (D0 : HDiv k F) := ⟨hF, hF', hl, hlk, hf0, hfD⟩
  have hB := CBaseT_base k F hF
  have hB' := CBaseT_base k F' hF'
  have hDP := principalDegreeZeroOfBaseFacts_holds CBaseT_base PadicSections.K.riemannRoch_algClosed
  have hD1f := hB.2.2.2.2.2.1
  have hD1' := hB'.2.2.2.2.2.1
  have hU' := hB'.2.1
  have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  obtain ⟨Ey, hEy, hEyD⟩ := PadicSections.K.kummerRootDivisorEqPullback_holds k F F' l f0 (D0 : HDiv k F) c hstd
  have hy0 := PadicSections.K.ClPerfFree_y0 c hl hf0
  have hdegD1 : HDiv.deg D1 = 0 := by
    have h1 := hDP k F' hF' (l • D1) ⟨h, hh, hD1⟩
    have h2 := (degHom k F').map_nsmul l D1
    change HDiv.deg _ = l • HDiv.deg _ at h2
    rw [h2, nsmul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hl0
  obtain ⟨g, G, hg0, hG, hoff⟩ := CPMove_gen CBaseT_base PadicSections.K.riemannRoch_algClosed k F' hF' D1 Ey.support
  set Dt : HDiv k F' := D1 + G with hDt
  have hDtoff : ∀ V ∈ Ey.support, Dt V = 0 := hoff
  have hdegG : HDiv.deg G = 0 := hDP k F' hF' G ⟨g, hg0, hG⟩
  have hdegDt : HDiv.deg Dt = 0 := by
    have h1 := (degHom k F').map_add D1 G
    change HDiv.deg _ = HDiv.deg _ + HDiv.deg _ at h1
    rw [hDt, h1, hdegD1, hdegG, add_zero]
  set h' : F' := h * g ^ l with hh'def
  have hh'0 : h' ≠ 0 := mul_ne_zero hh (pow_ne_zero _ hg0)
  have hh' : IsDivOf k F' h' (l • Dt) := by
    rw [hDt, smul_add]; exact isDivOf_mul_add₄ hD1 (isDivOf_pow_nsmul₁₂ hG l)
  have hE0 : c.push D1 ∈ DegreeZeroDivisors k F :=
    (AddMonoidHom.mem_ker).2 (by
      change HDiv.deg _ = 0
      rw [PadicSections.K.ClPerfGenA_deg c hD1f hD1', hdegD1])
  have hEt0 : c.push Dt ∈ DegreeZeroDivisors k F :=
    (AddMonoidHom.mem_ker).2 (by
      change HDiv.deg _ = 0
      rw [PadicSections.K.ClPerfGenA_deg c hD1f hD1', hdegDt])
  refine ⟨⟨c.push D1, hE0⟩, ?_, ?_⟩
  · have := PadicSections.K.kummerNormDivisorEqPushforward_holds k F F' l f0 (D0 : HDiv k F) c hstd h (l • D1) n hh hD1 hn
    rwa [map_nsmul] at this
  intro e he
  obtain ⟨ng, hng⟩ := PadicSections.K.kummerCoverNormMemBase_holds k F F' l f0 (D0 : HDiv k F) c hstd g
  have hdivg := PadicSections.K.kummerNormDivisorEqPushforward_holds k F F' l f0 (D0 : HDiv k F) c hstd g G ng hg0 hG hng
  have hng0 : ng ≠ 0 := by
    have := c.hfin
    rintro rfl
    rw [map_zero, PadicSections.K.ConjugateProduct, finprod_eq_prod_of_fintype] at hng
    exact Finset.prod_ne_zero_iff.2 (fun τ _ => (map_ne_zero τ).2 hg0) hng.symm
  have hcl : DegreeZeroClass (⟨c.push D1, hE0⟩ : DegreeZeroDivisors k F) = DegreeZeroClass ⟨c.push Dt, hEt0⟩ := by
    unfold DegreeZeroClass
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have e1 : ((-(⟨c.push D1, hE0⟩ : DegreeZeroDivisors k F) + ⟨c.push Dt, hEt0⟩ : DegreeZeroDivisors k F) : HDiv k F)
        = c.push G := by
      change -c.push D1 + c.push Dt = c.push G
      rw [hDt, map_add]; abel
    rw [e1]
    exact ⟨ng, hng0, hdivg⟩
  rw [hcl]
  obtain ⟨n', hn'⟩ := PadicSections.K.kummerCoverNormMemBase_holds k F F' l f0 (D0 : HDiv k F) c hstd h'
  have hdivn' := PadicSections.K.kummerNormDivisorEqPushforward_holds k F F' l f0 (D0 : HDiv k F) c hstd h' (l • Dt) n' hh'0 hh' hn'
  rw [map_nsmul] at hdivn'
  have hn'0 : n' ≠ 0 := by
    have := c.hfin
    rintro rfl
    rw [map_zero, PadicSections.K.ConjugateProduct, finprod_eq_prod_of_fintype] at hn'
    exact Finset.prod_ne_zero_iff.2 (fun τ _ => (map_ne_zero τ).2 hh'0) hn'.symm
  have hoffE : ∀ V ∈ Dt.support, Ey V = 0 := by
    intro V hV
    by_contra hne
    exact (Finsupp.mem_support_iff.1 hV) (hDtoff V (Finsupp.mem_support_iff.2 hne))
  have hdisDD : Disjoint (c.push Dt).support (D0 : HDiv k F).support := by
    rw [Finset.disjoint_left]
    intro P hP hPD
    have hP2 : P ∈ (Finsupp.mapDomain c.res Dt).support := hP
    have hsub := Finsupp.mapDomain_support (f := c.res) (s := Dt) hP2
    rw [Finset.mem_image] at hsub
    obtain ⟨P', hP', rfl⟩ := hsub
    have h1 := hoffE P' hP'
    rw [hEyD] at h1
    exact (Finsupp.mem_support_iff.1 hPD) h1
  have hdisj : Disjoint Ey.support (l • Dt).support := by
    rw [Finset.disjoint_left]
    intro V hV hV'
    rw [Finsupp.mem_support_iff] at hV'
    apply hV'
    rw [Finsupp.smul_apply, hDtoff V hV, smul_zero]
  have hyu : ∀ V ∈ Dt.support, V.1.valuation c.y = 1 := fun V hV => valuation_eq_one_of_isDivOf_apply_zero hU' hEy (hoffE V hV)
  have hEvf : IsValueOnDivisor (algebraMap F F' f0) Dt (ValueProdOnDivisor c.y Dt ^ l) := by
    rw [← c.hy, ← PadicSections.K.ClPairV1_pow hD1' hyu]
    exact evalOnDivisor_valueProdOnDivisor hD1' (fun V hV => by rw [map_pow, hyu V hV, one_pow])
  have hEvfD := PadicSections.K.ClPerf_proj k F F' l f0 (D0 : HDiv k F) c hstd f0 Dt _ hEvf
  have hhu : ∀ V ∈ Ey.support, V.1.valuation h' = 1 := fun V hV =>
    valuation_eq_one_of_isDivOf_apply_zero hU' hh' (Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 hdisj hV))
  have hEvh : IsValueOnDivisor h' Ey (ValueProdOnDivisor h' Ey) := evalOnDivisor_valueProdOnDivisor hD1' hhu
  have hEvn := PadicSections.K.normValueEqValueOnPullback_holds k F F' l f0 (D0 : HDiv k F) c hstd h' n' Ey _ hEyD hn' hEvh
  have hwr := PadicSections.K.divisorValue_weil_reciprocity₂ hF' PadicSections.K.weil_reciprocity_algClosed hU' hD1' hy0 hh'0 hEy hh' hdisj
  rw [valueProdOnDivisor_nsmul] at hwr
  have hpair := he ⟨c.push Dt, hEt0⟩ D0 n' f0 _ _ hn'0 hf0 hdivn' hfD hdisDD hEvn hEvfD
  rw [hpair, ← hwr]
  exact div_self (pow_ne_zero _ (valueProdOnDivisor_ne_zero _ _))

end G
end PadicSections

end
