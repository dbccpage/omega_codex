import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaZeroFiniteness.Lemmas
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TranslationStabilizer.NonvanishingTranslates
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Specialization

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_specialization_reduction_to_place {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    {T : ThetaVarietyData K Ω} {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π)
    (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {P : C.CurvePlace₂}
    (hP : C.IsGenericPointOver L P) {y₀ : T.M} (hy₀ : π P = ZarhinThetaJacobians.cl T y₀) (V : C.CurvePlace₂) (y : T.M)
    (hV : π V = ZarhinThetaJacobians.cl T y) : ∃ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
      (rp : C.CurvePlace₂ → C.CurvePlace₂), s.IsSpecializationOver L ∧ s.IsSpecializationOver (k0 K k Ω) ∧ C.IsCurveReductionAlong (k0 K k Ω) s u rd rp ∧ rp P = V ∧
      y - T.red s y₀ ∈ T.Λ := by
  have hkL : k0 K k Ω ≤ L := baseFixedField_le_of_closed hU L hL
  obtain ⟨s, hs1, hs2⟩ := (hXt p K k Ω hp hU C hC L P hkL hP).1 TrivialPlace V
    (fun c _ => trivialPlace_to c)
  have hsL : s.IsSpecializationOver L := fun a ha => hs1 a ha a (trivialPlace_to a)
  have hsk : s.IsSpecializationOver (k0 K k Ω) := fun a ha => hsL a (hkL ha)
  obtain ⟨u, rd, rp, hR⟩ := hJR p K k Ω hp hU C hC s hsk
  have hrp := hs2 u rd rp hR
  have e := (hπ P y₀ hy₀).2.2 s u rd rp hsk hR
  rw [hrp, hV] at e
  exact ⟨s, u, rd, rp, hsL, hsk, hR, hrp, (QuotientAddGroup.eq_iff_sub_mem).1 e⟩

theorem curve_value_const {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (V : C.CurvePlace₂) (c : Ω) :
    C.vl V (algebraMap Ω C.F c) = c := by
  have hex : ∃ a : Ω, V.1.valuation (algebraMap Ω C.F c - algebraMap Ω C.F a) < 1 :=
    ⟨c, by rw [sub_self, map_zero]; exact zero_lt_one⟩
  unfold Cv.vl
  rw [dif_pos hex]
  by_contra ha
  have hs := Classical.choose_spec hex
  set a := Classical.choose hex
  have hne : c - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  rw [← map_sub] at hs
  have hm : algebraMap Ω C.F (c - a) ∈ V.1 := V.2.1 _
  have hm' : algebraMap Ω C.F (c - a)⁻¹ ∈ V.1 := V.2.1 _
  have hu : V.1.valuation (algebraMap Ω C.F (c - a)) = 1 := by
    apply le_antisymm ((V.1.valuation_le_one_iff _).2 hm)
    have h1 := (V.1.valuation_le_one_iff _).2 hm'
    rw [map_inv₀, map_inv₀] at h1
    have hn : V.1.valuation (algebraMap Ω C.F (c - a)) ≠ 0 := by
      rw [Valuation.ne_zero_iff, map_ne_zero_iff _ (algebraMap Ω C.F).injective]; exact hne
    exact (inv_le_one₀ (zero_lt_iff.2 hn)).1 h1
  rw [hu] at hs
  exact lt_irrefl _ hs

theorem fixed_point_sum {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
    {L : IntermediateField K Ω} {n : ℕ} {B : Fin n → T.M} (hB : ∀ i, T.IsFixedOverSubfield L (B i)) :
    T.IsFixedOverSubfield L (∑ i, B i) := by
  intro σ hσ
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => hB i σ hσ

theorem exists_closed_field_fixing_finset {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (F : Finset T.M) :
    ∃ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L ∧ ∀ X ∈ F, T.IsFixedOverSubfield L X := by
  obtain ⟨L0, hL0, -⟩ := hT.o5h 0
  obtain ⟨L, hL, -, hF⟩ := PadicSections.G.ThetaSectionTranslateProduct.exists_closed_extension_forall_isRationalPoint hp hU T hT L0 hL0 F
  exact ⟨L, hL, hF⟩

end PadicSections.G.Mv
