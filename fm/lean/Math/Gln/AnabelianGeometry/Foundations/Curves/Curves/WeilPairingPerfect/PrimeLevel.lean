import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilPairingPerfect.PushforwardDegree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

namespace PadicSections
namespace K

open B V

theorem ClPerf_gen : PrimeLevelPerfectnessOfKummerCover := by
  intro apply_eq_root_pow_mul hPicZeroTorsionFree hFib hNm hDivY hDivisorOfNorm hCharacterProjectionTrace hEvN hEvSi hWR hMove
  intro k _ _ l hl hlk hdiv F _ _ hF e he x hx hx0
  classical
  have hB := CBaseT_base k F hF
  have hDP := principalDegreeZeroOfBaseFacts_holds CBaseT_base riemannRoch_algClosed
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hlD : ((l • D : DegreeZeroDivisors k F) : HDiv k F) ∈ Prin k F := by
    have h0 : ((l • D : DegreeZeroDivisors k F) : PicardZero k F) = 0 := by rw [QuotientAddGroup.mk_nsmul]; exact hx
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    exact h0
  rw [AddSubgroup.coe_nsmul] at hlD
  obtain ⟨f, hf0, hfD⟩ := hlD
  have hnp : ∀ g : F, g ^ l ≠ f := by
    intro g hg
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_pow hl.ne_zero] at hg
      exact hf0 hg.symm
    obtain ⟨G, hG⟩ := hB.2.2.1 g hg0
    have h1 : IsDivOf k F f (l • G) := hg ▸ isDivOf_pow_nsmul₁₂ hG l
    have h2 := ClPerfGenA_uniq hB.2.1 f _ _ h1 hfD
    have h3 : G = (D : HDiv k F) := by
      ext V
      have h4 := congrArg (fun X : HDiv k F => X V) h2
      simp only [Finsupp.smul_apply, nsmul_eq_mul] at h4
      exact mul_left_cancel₀ (by exact_mod_cast hl.ne_zero : (l : ℤ) ≠ 0) h4
    apply hx0
    show ((D : DegreeZeroDivisors k F) : PicardZero k F) = 0
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, ← h3]
    exact ⟨g, hg0, hG⟩
  obtain ⟨F', _, _, _, _, hF', ⟨c⟩⟩ := apply_eq_root_pow_mul k F hF l hl hlk f D hf0 hfD hnp
  have hstd : ClPerf_Std k F F' l f D := ⟨hF, hF', hl, hlk, hf0, hfD⟩
  have hB' := CBaseT_base k F' hF'
  have hD1 := hB.2.2.2.2.2.1
  have hD1' := hB'.2.2.2.2.2.1
  have hU' := hB'.2.1
  have hζ0 : c.ζ ≠ 0 := c.hζ.ne_zero hl.ne_zero
  obtain ⟨Ey, hEy, hEyD⟩ := hDivY k F F' l f D c hstd
  have hy0 := ClPerfFree_y0 c hl hf0
  have : Infinite (HPlace k F') := hB'.2.2.2.2.1
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset Ey.support
  have hQ0 : Ey Q = 0 := Finsupp.notMem_support_iff.1 hQ
  have hsQ0 : Ey (HPlace.push (ConstantPreservingAut₄ (k := k) c.si) Q) = 0 := by
    rw [hEyD, ClPerfGenA_res, ← hEyD, hQ0]
  set sQ := HPlace.push (ConstantPreservingAut₄ (k := k) c.si) Q with hsQdef
  set Zd : HDiv k F' := Finsupp.single sQ 1 - Finsupp.single Q 1 with hZd
  have hZdeg : Zd ∈ DegreeZeroDivisors k F' := (AddMonoidHom.mem_ker).2 (deg_single_sub_single_eq_zero₂ sQ Q hD1')
  obtain ⟨w, hw⟩ := hdiv F' hF' (QuotientAddGroup.mk (⟨Zd, hZdeg⟩ : DegreeZeroDivisors k F'))
  obtain ⟨Dt0, rfl⟩ := QuotientAddGroup.mk_surjective w
  have hP0 : -((l • Dt0 : DegreeZeroDivisors k F') : HDiv k F') + Zd ∈ Prin k F' := by
    have h1 : ((l • Dt0 : DegreeZeroDivisors k F') : PicardZero k F') = QuotientAddGroup.mk ⟨Zd, hZdeg⟩ := by
      rw [QuotientAddGroup.mk_nsmul]; exact hw
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h1
    simpa using h1
  obtain ⟨h0, hh00, hh0⟩ := hP0
  obtain ⟨g, G, hg0, hG, hoff⟩ := hMove k F' hF' (Dt0 : HDiv k F') Ey.support
  set Dt : HDiv k F' := (Dt0 : HDiv k F') + G with hDt
  have hh : IsDivOf k F' (g ^ l / h0) (l • Dt - Zd) := by
    have e1 : l • Dt - Zd = l • G - (-((l • Dt0 : DegreeZeroDivisors k F') : HDiv k F') + Zd) := by
      rw [AddSubgroup.coe_nsmul, hDt, smul_add]; abel
    rw [e1]
    exact isDivOf_div_sub₄ (isDivOf_pow_nsmul₁₂ hG l) hh0
  have hhne : g ^ l / h0 ≠ 0 := div_ne_zero (pow_ne_zero _ hg0) hh00
  have hDtoff : ∀ V ∈ Ey.support, Dt V = 0 := hoff
  have hdisj : Disjoint Ey.support (l • Dt - Zd).support := by
    rw [Finset.disjoint_left]
    intro V hV hV'
    rw [Finsupp.mem_support_iff] at hV'
    apply hV'
    have hVQ : Q ≠ V := fun h => hQ (h ▸ hV)
    have hVsQ : sQ ≠ V := fun h => (Finsupp.mem_support_iff.1 hV) (h ▸ hsQ0)
    rw [hZd, Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply, hDtoff V hV, smul_zero,
      Finsupp.single_apply, Finsupp.single_apply, if_neg hVQ, if_neg hVsQ, sub_zero, sub_zero]
  obtain ⟨n, hn⟩ := hNm k F F' l f D c hstd (g ^ l / h0)
  have hdivn := hDivisorOfNorm k F F' l f D c hstd (g ^ l / h0) (l • Dt - Zd) n hhne hh hn
  have hpush : c.push (l • Dt - Zd) = l • c.push Dt := by
    rw [map_sub, map_nsmul, hZd, pushforward_single_conjugate_sub_single, sub_zero]
  rw [hpush] at hdivn
  have hn0 : n ≠ 0 := by
    have := c.hfin
    rintro rfl
    rw [map_zero, ConjugateProduct, finprod_eq_prod_of_fintype] at hn
    exact Finset.prod_ne_zero_iff.2 (fun τ _ => (map_ne_zero τ).2 hhne) hn.symm
  have hDtdeg : HDiv.deg Dt = 0 := by
    have h1 := (degHom k F').map_add (Dt0 : HDiv k F') G
    change HDiv.deg _ = HDiv.deg _ + HDiv.deg _ at h1
    rw [hDt, h1, hDP k F' hF' G ⟨g, hg0, hG⟩, add_zero]
    exact Dt0.2
  have hD'0 : c.push Dt ∈ DegreeZeroDivisors k F :=
    (AddMonoidHom.mem_ker).2 (by
      change HDiv.deg _ = 0
      rw [ClPerfGenA_deg c hD1 hD1']
      exact hDtdeg)
  have hoffE : ∀ V ∈ Dt.support, Ey V = 0 := by
    intro V hV
    by_contra hne
    exact (Finsupp.mem_support_iff.1 hV) (hDtoff V (Finsupp.mem_support_iff.2 hne))
  have hdisDD : Disjoint (D : HDiv k F).support (c.push Dt).support := by
    rw [Finset.disjoint_right]
    intro P hP hPD
    have hP2 : P ∈ (Finsupp.mapDomain c.res Dt).support := hP
    have hsub := Finsupp.mapDomain_support (f := c.res) (s := Dt) hP2
    rw [Finset.mem_image] at hsub
    obtain ⟨P', hP', rfl⟩ := hsub
    have h1 := hoffE P' hP'
    rw [hEyD] at h1
    exact (Finsupp.mem_support_iff.1 hPD) h1
  have hyu : ∀ V ∈ Dt.support, V.1.valuation c.y = 1 := fun V hV => valuation_eq_one_of_isDivOf_apply_zero hU' hEy (hoffE V hV)
  have hEvf : IsValueOnDivisor (algebraMap F F' f) Dt (ValueProdOnDivisor c.y Dt ^ l) := by
    rw [← c.hy, ← ClPairV1_pow hD1' hyu]
    exact evalOnDivisor_valueProdOnDivisor hD1' (fun V hV => by rw [map_pow, hyu V hV, one_pow])
  have hEvfD' := hCharacterProjectionTrace k F F' l f D c hstd f Dt _ hEvf
  have hhu : ∀ V ∈ Ey.support, V.1.valuation (g ^ l / h0) = 1 := fun V hV =>
    valuation_eq_one_of_isDivOf_apply_zero hU' hh (Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 hdisj hV))
  have hEvh : IsValueOnDivisor (g ^ l / h0) Ey (ValueProdOnDivisor (g ^ l / h0) Ey) := evalOnDivisor_valueProdOnDivisor hD1' hhu
  have hEvn := hEvN k F F' l f D c hstd (g ^ l / h0) n Ey _ hEyD hn hEvh
  have hwr := divisorValue_weil_reciprocity₂ hF' hWR hU' hD1' hy0 hhne hEy hh hdisj
  rw [valueProdOnDivisor_sub, valueProdOnDivisor_nsmul] at hwr
  have hyQ : Q.1.valuation c.y = 1 := valuation_eq_one_of_isDivOf_apply_zero hU' hEy hQ0
  have hvQ := isValue_unitValueAtPlace Q (hD1' Q) hyQ
  have hvs := hEvSi k F F' l f D c hstd Q _ hvQ
  have hZ : ValueProdOnDivisor c.y Zd = c.ζ⁻¹ := by
    rw [hZd, valueProdOnDivisor_sub]
    unfold ValueProdOnDivisor
    rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), zpow_one,
      zpow_one, unitValueAtPlace_eq_of_value hvs (mul_ne_zero (inv_ne_zero hζ0) (unitValueAtPlace_ne_zero Q c.y)),
      mul_div_assoc, div_self (unitValueAtPlace_ne_zero Q c.y), mul_one]
  have hpair := he D ⟨c.push Dt, hD'0⟩ f n (ValueProdOnDivisor c.y Dt ^ l) (ValueProdOnDivisor (g ^ l / h0) Ey)
    hf0 hn0 hfD hdivn hdisDD hEvfD' hEvn
  refine ⟨DegreeZeroClass ⟨c.push Dt, hD'0⟩, ?_, ?_⟩
  · show l • ((⟨c.push Dt, hD'0⟩ : DegreeZeroDivisors k F) : PicardZero k F) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      AddSubgroup.coe_nsmul]
    exact ⟨n, hn0, hdivn⟩
  · rw [hpair, ← hwr, hZ, div_div_cancel₀ (pow_ne_zero _ (valueProdOnDivisor_ne_zero _ _))]
    intro h1
    have h2 : c.ζ ^ 1 = 1 := by rw [pow_one]; exact inv_eq_one.1 h1
    rw [c.hζ.pow_eq_one_iff_dvd, Nat.dvd_one] at h2
    exact hl.one_lt.ne' h2

end K
end PadicSections
