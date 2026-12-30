import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.TorsionPushforward
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Main

namespace PadicSections
namespace G
namespace ConormValuePower

open B V FrobeniusTraceConstantExtension

variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Field F] [Algebra Om F]

theorem supp_con {cP : HPlace k K → HPlace Om F} (hinj : Function.Injective cP) (X : HDiv k K)
    (W : HPlace Om F) (hW : conDiv cP X W ≠ 0) : ∃ P, W = cP P ∧ X P ≠ 0 := by
  by_cases h : W ∈ Set.range cP
  · obtain ⟨P, rfl⟩ := h
    exact ⟨P, rfl, by rwa [ConstantDivisorValues.conDiv_apply hinj] at hW⟩
  · exact absurd (ConstantDivisorValues.conDiv_notin X W h) hW

theorem single_sub_single_sub_smul_apply_eq_zero {cP : HPlace k K → HPlace Om F} (hinj : Function.Injective cP)
    {xP : HPlace Om F} (hoff : ∀ P, xP ≠ cP P) (n : ℕ) (E : HDiv Om F) {P1 P : HPlace k K}
    (h1 : P ≠ P1) (h2 : E (cP P) = 0) :
    (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - n • E : HDiv Om F) (cP P) = 0 := by
  classical
  have h3 : cP P1 ≠ cP P := fun h => h1 (hinj h).symm
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, h2, hoff P, h3,
    if_false, smul_zero, sub_zero]

theorem push_single (s : ConstantPreservingAut₃ Om F) (V : HPlace Om F) :
    HDiv.push s (Finsupp.single V (1 : ℤ)) = Finsupp.single (HPlace.push s V) 1 := by
  unfold HDiv.push
  rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]

theorem push_at {s : ConstantPreservingAut₃ Om F} {W : HPlace Om F} (hW : HPlace.push s W = W) (X : HDiv Om F) :
    HDiv.push s X W = X W := by
  have := HDiv.push_apply s X W
  rwa [hW] at this

variable [IsAlgClosed Om] [Algebra K F]

theorem claim1 (hFF : IsFunField Om F) {cP : HPlace k K → HPlace Om F}
    (hinj : Function.Injective cP) {xP : HPlace Om F} (hoff : ∀ P, xP ≠ cP P)
    {n : ℕ} {f : K} (hf0 : f ≠ 0) {D : HDiv k K}
    (hfF : IsDivOf Om F (algebraMap K F f) (conDiv cP (n • D)))
    {g : F} (hg0 : g ≠ 0) {E : HDiv Om F} {P1 : HPlace k K}
    (hgdiv : IsDivOf Om F g (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - n • E))
    (hDoff : ∀ P, D P ≠ 0 → P ≠ P1 ∧ E (cP P) = 0)
    {w z : Om} (hw : IsValueAtPlace xP (algebraMap K F f) w) (hw0 : w ≠ 0)
    (hz : IsValueOnDivisor (algebraMap K F f) (Finsupp.single (cP P1) 1) z) :
    (ValueProdOnDivisor (algebraMap K F f) E * ValueProdOnDivisor g (conDiv cP D)) ^ n = w / z := by
  classical
  obtain ⟨-, hunif, -, -, -, hdeg, -⟩ := CBaseT_base Om F hFF
  set fF := algebraMap K F f
  have hfF0 : fF ≠ 0 := (map_ne_zero _).2 hf0
  set Dg : HDiv Om F := Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - n • E
  have hsupp : ∀ W, conDiv cP (n • D) W ≠ 0 → Dg W = 0 := by
    intro W hW
    obtain ⟨P, rfl, hP⟩ := supp_con hinj _ W hW
    have hP' : D P ≠ 0 := by
      intro h0; apply hP; rw [Finsupp.smul_apply, h0, smul_zero]
    obtain ⟨h1, h2⟩ := hDoff P hP'
    have h3 : cP P1 ≠ cP P := fun h => h1 (hinj h).symm
    simp only [Dg, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, h2, hoff P, h3,
      if_false, smul_zero, sub_zero]
  have hdisj : Disjoint (conDiv cP (n • D)).support Dg.support := by
    rw [Finset.disjoint_left]
    intro W h1 h2
    exact (Finsupp.mem_support_iff.1 h2) (hsupp W (Finsupp.mem_support_iff.1 h1))
  have hfu : ∀ W ∈ Dg.support, W.1.valuation fF = 1 := by
    intro W hW
    apply valuation_eq_one_of_isDivOf_apply_zero hunif hfF
    by_contra h
    exact Finset.disjoint_left.1 hdisj (Finsupp.mem_support_iff.2 h) hW
  have hgu : ∀ W ∈ (conDiv cP (n • D)).support, W.1.valuation g = 1 := fun W hW =>
    valuation_eq_one_of_isDivOf_apply_zero hunif hgdiv (hsupp W (Finsupp.mem_support_iff.1 hW))
  have hWR := PadicSections.K.weil_reciprocity_algClosed Om F hFF fF g _ _ hfF0 hg0 hfF hgdiv hdisj _ _
    (evalOnDivisor_valueProdOnDivisor hdeg hfu) (evalOnDivisor_valueProdOnDivisor hdeg hgu)
  have e1 : ValueProdOnDivisor fF (Finsupp.single xP 1) = w := by
    rw [ConstantDivisorValues.P_single]; exact unitValueAtPlace_eq_of_value hw hw0
  have e2 : ValueProdOnDivisor fF (Finsupp.single (cP P1) 1) = z := (eq_valueProdOnDivisor_of_evalOnDivisor hz).symm
  have e3 : conDiv cP (n • D) = n • conDiv cP D := map_nsmul _ _ _
  rw [e3, valueProdOnDivisor_nsmul] at hWR
  simp only [Dg, valueProdOnDivisor_sub, valueProdOnDivisor_nsmul, e1, e2] at hWR
  have hA := valueProdOnDivisor_ne_zero fF E
  rw [mul_pow, ← hWR]
  field_simp

end ConormValuePower
end G
end PadicSections
