import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.QuotientForm
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.ReductionFromDivisors

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

def ExistsFiniteRationalPoint : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
    ∃ Q : C.CurvePlace₂, Q ≠ C.inf ∧ C.IsRationalPointOver (k0 K k Ω) Q

theorem gaussUnitDivisorReduces_of_existsFiniteRationalPoint (hQ2 : ExistsFiniteRationalPoint) : GaussUnitDivisorReduces := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC s hs u rd hR rp hrp f Df Drf hf0 hDf hDrf
  have H : IsReductionSetting k p C s u rd rp := ⟨hp, hU, hC, hs, hR, hrp⟩
  have hF : B.IsFunField Ω C.F := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  haveI := hΩ
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  obtain ⟨Q, hQ, hQpt⟩ := hQ2 p K k Ω hp hU C hC
  obtain ⟨N, a, a', ha0, ha'0, haL, ha'L, heq⟩ := exists_mul_eq_mem_riemannRochSpace_smul_inf H f hf0
  have haF : (a : C.F) ≠ 0 := fun h => ha0 (by rw [show a = 0 from Subtype.ext h, map_zero])
  have ha'F : (a' : C.F) ≠ 0 := fun h => ha'0 (by rw [show a' = 0 from Subtype.ext h, map_zero])
  obtain ⟨Da, hDa⟩ := hdiv _ haF
  obtain ⟨Da', hDa'⟩ := hdiv _ ha'F
  obtain ⟨Dra, hDra⟩ := hdiv _ ha0
  obtain ⟨Dra', hDra'⟩ := hdiv _ ha'0
  have e1 := divisor_reduction_eq_mapDomain H hQ hQpt a ha0 haL hDa hDra
  have e2 := divisor_reduction_eq_mapDomain H hQ hQpt a' ha'0 ha'L hDa' hDra'
  have hu : f * a' = a := Subtype.ext heq
  have hm1 := PadicSections.G.DivisorAutomorphismAction.isDivOf_mul hDf hDa'
  rw [heq] at hm1
  have e3 := isDivOf_unique_of_isFunField₂ hF hm1 hDa
  have hm2 := PadicSections.G.DivisorAutomorphismAction.isDivOf_mul hDrf hDra'
  rw [← map_mul, hu] at hm2
  have e4 := isDivOf_unique_of_isFunField₂ hF hm2 hDra
  have hlin : Finsupp.mapDomain rp (Da - Da') =
      Finsupp.mapDomain rp Da - Finsupp.mapDomain rp Da' :=
    map_sub (Finsupp.mapDomain.addMonoidHom rp) Da Da'
  have e5 : Df = Da - Da' := by rw [← e3]; abel
  rw [e5, hlin, ← e1, ← e2, ← e4]
  abel

theorem JR_of_existsFiniteRationalPoint (hQ2 : ExistsFiniteRationalPoint) : CurveWithFormFifthStatement := JR_of_gaussUnitDivisorReduces (gaussUnitDivisorReduces_of_existsFiniteRationalPoint hQ2)

end PadicSections.G.ThetaVarieties
