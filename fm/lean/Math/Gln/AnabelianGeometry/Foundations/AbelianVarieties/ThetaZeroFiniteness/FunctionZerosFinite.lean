import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaZeroFiniteness.Lemmas

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_sub_mem_lattice_and_eq_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π)
    (hXt : PlaceDivisorEleventhStatement) (hJR : CurveWithFormFifthStatement) (hS0b : S0b) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {P : C.CurvePlace₂}
    (hP : C.IsGenericPointOver L P) {y₀ : T.M} (hy₀ : π P = ZarhinThetaJacobians.cl T y₀) {n : ℕ} (hn : 2 ≤ n) {A : T.M}
    (hA : T.IsFixedOverSubfield L A) {f : T.M → Ω} (hf : f ∈ T.Sec L n A) (hf0 : f y₀ = 0) (V : C.CurvePlace₂) (y : T.M)
    (hV : π V = ZarhinThetaJacobians.cl T y) : ∃ z : T.M, y - z ∈ T.Λ ∧ f z = 0 := by
  have hkL : k0 K k Ω ≤ L := baseFixedField_le_of_closed hU L hL
  obtain ⟨s, hs1, hs2⟩ := (hXt p K k Ω hp hU C hC L P hkL hP).1 TrivialPlace V
    (fun c _ => trivialPlace_to c)
  have hsL : s.IsSpecializationOver L := fun a ha => hs1 a ha a (trivialPlace_to a)
  have hsk : s.IsSpecializationOver (k0 K k Ω) := fun a ha => hsL a (hkL ha)
  obtain ⟨u, rd, rp, hR⟩ := hJR p K k Ω hp hU C hC s hsk
  have hrp := hs2 u rd rp hR
  have e := (hπ P y₀ hy₀).2.2 s u rd rp hsk hR
  rw [hrp, hV] at e
  refine ⟨T.red s y₀, (QuotientAddGroup.eq_iff_sub_mem).1 e, ?_⟩
  exact (hS0b p K k Ω hp hU h T hT L hL n A f hn hA hf).2.2.1 s y₀ hsL hf0

theorem valuation_lt_one_of_placeValue_eq_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) {V : C.CurvePlace₂} {φ : C.F} (hm : φ ∈ V.1) (h0 : C.vl V φ = 0) :
    V.1.valuation φ < 1 := by
  have hex : ∃ a : Ω, V.1.valuation (φ - algebraMap Ω C.F a) < 1 :=
    ⟨_, PadicSections.G.fontaineMazurCompatibleSystem₂_value hF hm⟩
  have hs := Classical.choose_spec hex
  have e : C.vl V φ = Classical.choose hex := by unfold Cv.vl; rw [dif_pos hex]
  rw [← e, h0, map_zero, sub_zero] at hs
  exact hs

theorem finite_places_placeValue_eq_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
    (hF : B.IsFunField Ω C.F) {φ : C.F} (hφ : φ ≠ 0) :
    {V : C.CurvePlace₂ | φ ∈ V.1 ∧ C.vl V φ = 0}.Finite :=
  (PadicSections.G.OOpMvB_fin_zero hF hφ).subset fun V hV => valuation_lt_one_of_placeValue_eq_zero C hF hV.1 hV.2

end PadicSections.G.Mv
