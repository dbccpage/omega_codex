import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PowerOfValues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsion

namespace PadicSections
namespace G
namespace TorsionValueComparison

open B V FrobeniusTraceConstantExtension ConormValuePower

variable {k K Om F : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Field Om]
  [IsAlgClosed Om] [Field F] [Algebra Om F] [Algebra K F] [Algebra K Om]

theorem claim2 (hK : IsFunField k K) (hFF : IsFunField Om F) {cP : HPlace k K → HPlace Om F}
    (hinj : Function.Injective cP) {xP : HPlace Om F} (hoff : ∀ P, xP ≠ cP P)
    (σ : Om ≃ₐ[K] Om) (s' : ConstantPreservingAut₃ Om F)
    (hτ : ∀ x : Om, s'.σ (algebraMap Om F x) = algebraMap Om F (σ x))
    (hK' : ∀ a : K, s'.σ (algebraMap K F a) = algebraMap K F a)
    (hcfix : ∀ P, HPlace.push s' (cP P) = cP P) (hxfix : HPlace.push s' xP = xP)
    (hdivc : ∀ (f : K) (D : HDiv k K), f ≠ 0 → IsDivOf k K f D →
      IsDivOf Om F (algebraMap K F f) (conDiv cP D))
    (hevc : ∀ (f : K) (D : HDiv k K) (z : k), IsValueOnDivisor f D z →
      IsValueOnDivisor (algebraMap K F f) (conDiv cP D) (algebraMap K Om (algebraMap k K z)))
    {n : ℕ} {f : K} (hf0 : f ≠ 0) {D : HDiv k K} (hD0 : HDiv.deg D = 0)
    (hfdiv : IsDivOf k K f (n • D)) {D1 : HDiv k K} {t : K} (ht0 : t ≠ 0)
    (htdiv : IsDivOf k K t (n • D1))
    {g : F} (hg0 : g ≠ 0) {E : HDiv Om F} {P1 : HPlace k K}
    (hgdiv : IsDivOf Om F g (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - n • E))
    {v : F} (hv0 : v ≠ 0) (hvdiv : IsDivOf Om F v (HDiv.push s' E - E - conDiv cP D1))
    (hDoff : ∀ P, D P ≠ 0 → P ≠ P1 ∧ E (cP P) = 0 ∧ D1 P = 0) :
    σ (ValueProdOnDivisor (algebraMap K F f) E * ValueProdOnDivisor g (conDiv cP D)) =
      algebraMap K Om (algebraMap k K (ValueProdOnDivisor f D1 / ValueProdOnDivisor t D)) *
        (ValueProdOnDivisor (algebraMap K F f) E * ValueProdOnDivisor g (conDiv cP D)) := by
  classical
  obtain ⟨-, hunif, -, -, -, hdeg, -⟩ := CBaseT_base Om F hFF
  obtain ⟨-, hunifK, -, -, -, hdegK, -⟩ := CBaseT_base k K hK
  set fF := algebraMap K F f with hfFdef
  have hfF := hdivc f (n • D) hf0 hfdiv
  have hfF0 : fF ≠ 0 := (map_ne_zero _).2 hf0
  have hnD : ∀ P, (n • D) P ≠ 0 → D P ≠ 0 := fun P h h0 => h (by
    rw [Finsupp.smul_apply, h0, smul_zero])
  have haEv : IsValueOnDivisor f D1 (ValueProdOnDivisor f D1) := evalOnDivisor_valueProdOnDivisor hdegK fun P hP =>
    valuation_eq_one_of_isDivOf_apply_zero hunifK hfdiv (by
      by_contra h
      exact Finsupp.mem_support_iff.1 hP (hDoff P (hnD P h)).2.2)
  have hbEv : IsValueOnDivisor t D (ValueProdOnDivisor t D) := evalOnDivisor_valueProdOnDivisor hdegK fun P hP =>
    valuation_eq_one_of_isDivOf_apply_zero hunifK htdiv (by
      rw [Finsupp.smul_apply, (hDoff P (Finsupp.mem_support_iff.1 hP)).2.2, smul_zero])
  have hA' : ValueProdOnDivisor fF (conDiv cP D1) = algebraMap K Om (algebraMap k K (ValueProdOnDivisor f D1)) :=
    (eq_valueProdOnDivisor_of_evalOnDivisor (hevc f D1 _ haEv)).symm
  have hB' : ValueProdOnDivisor (algebraMap K F t) (conDiv cP D) =
      algebraMap K Om (algebraMap k K (ValueProdOnDivisor t D)) :=
    (eq_valueProdOnDivisor_of_evalOnDivisor (hevc t D _ hbEv)).symm
  have hEu : ∀ W ∈ E.support, W.1.valuation fF = 1 := by
    intro W hW
    apply valuation_eq_one_of_isDivOf_apply_zero hunif hfF
    by_contra h
    obtain ⟨P, rfl, hP⟩ := supp_con hinj _ W h
    exact Finsupp.mem_support_iff.1 hW (hDoff P (hnD P hP)).2.1
  have hOnK : ActsOnConstantsBy s' σ.toRingEquiv := fun c => hτ c
  have hσA : σ (ValueProdOnDivisor fF E) = ValueProdOnDivisor fF (HDiv.push s' E) := by
    have := ConstantDivisorValues.P_tau hdeg s' σ.toRingEquiv hOnK hEu
    rw [hK' f] at this
    exact this
  set Dg : HDiv Om F := Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - n • E with hDg
  have hDgz : ∀ P, D P ≠ 0 → Dg (cP P) = 0 := fun P hP =>
    single_sub_single_sub_smul_apply_eq_zero hinj hoff n E (hDoff P hP).1 (hDoff P hP).2.1
  have hgu : ∀ W ∈ (conDiv cP D).support, W.1.valuation g = 1 := by
    intro W hW
    obtain ⟨P, rfl, hP⟩ := supp_con hinj _ W (Finsupp.mem_support_iff.1 hW)
    exact valuation_eq_one_of_isDivOf_apply_zero hunif hgdiv (hDgz P hP)
  have hσB : σ (ValueProdOnDivisor g (conDiv cP D)) = ValueProdOnDivisor (s'.σ g) (conDiv cP D) := by
    have := ConstantDivisorValues.P_tau hdeg s' σ.toRingEquiv hOnK hgu
    rw [ConstantDivisorValues.conDiv_push s' hcfix] at this
    exact this
  have hpDg : HDiv.push s' Dg =
      Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - n • HDiv.push s' E := by
    simp only [hDg, map_sub, map_nsmul, push_single, hxfix, hcfix]
  have h1 := isDivOf_push₆ s' hgdiv
  have h2 := hdivc t (n • D1) ht0 htdiv
  have h3 := isDivOf_pow_nsmul₁₂ hvdiv n
  have hwdiv : IsDivOf Om F (s'.σ g * (algebraMap K F t * v ^ n) / g) 0 := by
    have h4 := isDivOf_div_sub₄ (isDivOf_mul_add₄ h1 (isDivOf_mul_add₄ h2 h3)) hgdiv
    have hdz : HDiv.push s' Dg + (conDiv cP (n • D1) + n • (HDiv.push s' E - E - conDiv cP D1))
        - Dg = 0 := by
      rw [hpDg, map_nsmul]
      simp only [hDg, smul_sub]
      abel
    rw [hdz] at h4
    exact h4
  obtain ⟨c0, hc0⟩ := exists_const_of_isDivOf_zero CBaseT_base hFF hwdiv
  have hsg0 : s'.σ g ≠ 0 := by simpa using hg0
  have ht0' : algebraMap K F t ≠ 0 := (map_ne_zero _).2 ht0
  have hc00 : c0 ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc0
    exact (div_ne_zero (mul_ne_zero hsg0 (mul_ne_zero ht0' (pow_ne_zero _ hv0))) hg0) hc0.symm
  have heq : s'.σ g * (algebraMap K F t * v ^ n) = algebraMap Om F c0 * g := by
    rw [hc0]; field_simp
  have hsgu : ∀ W ∈ (conDiv cP D).support, W.1.valuation (s'.σ g) = 1 := by
    intro W hW
    obtain ⟨P, rfl, hP⟩ := supp_con hinj _ W (Finsupp.mem_support_iff.1 hW)
    exact valuation_eq_one_of_isDivOf_apply_zero hunif h1 (by rw [push_at (hcfix P)]; exact hDgz P hP)
  have htu : ∀ W ∈ (conDiv cP D).support, W.1.valuation (algebraMap K F t) = 1 := by
    intro W hW
    obtain ⟨P, rfl, hP⟩ := supp_con hinj _ W (Finsupp.mem_support_iff.1 hW)
    exact valuation_eq_one_of_isDivOf_apply_zero hunif h2 (by
      rw [ConstantDivisorValues.conDiv_apply hinj, Finsupp.smul_apply, (hDoff P hP).2.2, smul_zero])
  have hvz : ∀ P, D P ≠ 0 → (HDiv.push s' E - E - conDiv cP D1) (cP P) = 0 := by
    intro P hP
    simp only [Finsupp.sub_apply]
    rw [push_at (hcfix P), ConstantDivisorValues.conDiv_apply hinj, (hDoff P hP).2.1, (hDoff P hP).2.2]
    simp
  have hvu : ∀ W ∈ (conDiv cP D).support, W.1.valuation v = 1 := by
    intro W hW
    obtain ⟨P, rfl, hP⟩ := supp_con hinj _ W (Finsupp.mem_support_iff.1 hW)
    exact valuation_eq_one_of_isDivOf_apply_zero hunif hvdiv (hvz P hP)
  have hvnu : ∀ W ∈ (conDiv cP D).support, W.1.valuation (v ^ n) = 1 := fun W hW => by
    rw [map_pow, hvu W hW, one_pow]
  have hPeq := congrArg (fun z => ValueProdOnDivisor z (conDiv cP D)) heq
  rw [ConstantDivisorValues.P_mul hdeg hsgu (fun W hW => by rw [map_mul, htu W hW, hvnu W hW, one_mul]),
    ConstantDivisorValues.P_mul hdeg htu hvnu, PicTorsionPushInverse.P_pow hdeg hvu,
    ConstantDivisorValues.P_mul hdeg (fun W _ => place_valuation_nonzero_const W hc00) hgu, ConstantDivisorValues.P_const hc00,
    ConstantDivisorValues.conDiv_sum, ConstantDivisorValues.sum_id_deg hdegK, hD0, zpow_zero, one_mul, hB'] at hPeq
  have hdisj : Disjoint (conDiv cP (n • D)).support (HDiv.push s' E - E - conDiv cP D1).support := by
    rw [Finset.disjoint_left]
    intro W h1' h2'
    obtain ⟨P, rfl, hP⟩ := supp_con hinj _ W (Finsupp.mem_support_iff.1 h1')
    exact Finsupp.mem_support_iff.1 h2' (hvz P (hnD P hP))
  have hfu2 : ∀ W ∈ (HDiv.push s' E - E - conDiv cP D1).support, W.1.valuation fF = 1 := by
    intro W hW
    apply valuation_eq_one_of_isDivOf_apply_zero hunif hfF
    by_contra h
    exact Finset.disjoint_left.1 hdisj (Finsupp.mem_support_iff.2 h) hW
  have hvu2 : ∀ W ∈ (conDiv cP (n • D)).support, W.1.valuation v = 1 := by
    intro W hW
    obtain ⟨P, rfl, hP⟩ := supp_con hinj _ W (Finsupp.mem_support_iff.1 hW)
    exact valuation_eq_one_of_isDivOf_apply_zero hunif hvdiv (hvz P (hnD P hP))
  have hWR := PadicSections.K.weil_reciprocity_algClosed Om F hFF fF v _ _ hfF0 hv0 hfF hvdiv hdisj _ _
    (evalOnDivisor_valueProdOnDivisor hdeg hfu2) (evalOnDivisor_valueProdOnDivisor hdeg hvu2)
  have e3 : conDiv cP (n • D) = n • conDiv cP D := map_nsmul _ _ _
  rw [e3, valueProdOnDivisor_nsmul, valueProdOnDivisor_sub, valueProdOnDivisor_sub, hA'] at hWR
  rw [map_mul, hσA, hσB, map_div₀, map_div₀]
  have hA0 := valueProdOnDivisor_ne_zero fF E
  have hV0 := valueProdOnDivisor_ne_zero v (conDiv cP D)
  have hb0 : algebraMap K Om (algebraMap k K (ValueProdOnDivisor t D)) ≠ 0 := by
    simpa using valueProdOnDivisor_ne_zero t D
  have ha0 : algebraMap K Om (algebraMap k K (ValueProdOnDivisor f D1)) ≠ 0 := by
    simpa using valueProdOnDivisor_ne_zero f D1
  have hpE : ValueProdOnDivisor fF (HDiv.push s' E) = ValueProdOnDivisor fF E *
      algebraMap K Om (algebraMap k K (ValueProdOnDivisor f D1)) * ValueProdOnDivisor v (conDiv cP D) ^ n := by
    rw [← hWR]; field_simp
  have hsB : ValueProdOnDivisor (s'.σ g) (conDiv cP D) = ValueProdOnDivisor g (conDiv cP D) /
      (algebraMap K Om (algebraMap k K (ValueProdOnDivisor t D)) * ValueProdOnDivisor v (conDiv cP D) ^ n) := by
    rw [← hPeq]; field_simp
  rw [hpE, hsB]
  field_simp

end TorsionValueComparison
end G
end PadicSections
