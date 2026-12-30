import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.Units

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_fibre_uniformizer (hCr : PlaceDivisorNinthStatement) (hJ8 : J8) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hUm : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (s : Sp Ω) (u : ValuationSubring C.F)
    (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂) (hs0 : s.IsSpecializationOver (k0 K k Ω)) (hRj : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp)
    (P0 Q0 : C.CurvePlace₂) (hP0 : rp P0 = P0) (hPt : C.IsRationalPointOver (k0 K k Ω) P0) (hQ0 : rp Q0 = P0) :
    ∃ τ ∈ C.FunctionSubfieldOver (k0 K k Ω), ∃ ε : Ω, B.IsUnif P0 τ ∧ B.IsUnif Q0 (τ - algebraMap Ω C.F ε) ∧
      s.SpecializesTo₂ ε 0 ∧ ∀ x, rp x = P0 → τ ∈ x.1 ∧ (x ≠ P0 → x.1.valuation τ = 1) ∧
        (x ≠ Q0 → x.1.valuation (τ - algebraMap Ω C.F ε) = 1) := by
  have hΩ : IsAlgClosed Ω := hUm.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  obtain ⟨τ, hτ, hτu⟩ := hPt.1
  have hτP : τ ∈ P0.1 := (P0.1.valuation_le_one_iff τ).1 hτu.1.le
  have hv0 : C.vl P0 τ = 0 := C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ P0 (by rw [map_zero, sub_zero]; exact hτu.1)
  have hU' : ∀ x, rp x = P0 → B.IsUnif (rp x) (τ - algebraMap Ω C.F (C.vl (rp x) τ)) := by
    intro x hx; rw [hx, hv0, map_zero, sub_zero]; exact hτu
  have hm' : ∀ x, rp x = P0 → τ ∈ (rp x).1 := fun x hx => hx ▸ hτP
  obtain ⟨⟨hQU, huQ⟩, -⟩ :=
    hCr p K k Ω hp hUm C hC s u rd rp hs0 hRj Q0 τ hτ (hm' Q0 hQ0) (hU' Q0 hQ0)
  obtain ⟨⟨-, huP⟩, -⟩ :=
    hCr p K k Ω hp hUm C hC s u rd rp hs0 hRj P0 τ hτ (hm' P0 hP0) (hU' P0 hP0)
  have h8 := (hJ8 p K k Ω hp hUm C hC s u rd rp hs0 hRj).1
  have exists_place_above₆ : ∀ x, rp x = P0 → τ ∈ x.1 ∧ s.SpecializesTo₂ (C.vl x τ) 0 := by
    intro x hx
    have := ((h8 x P0).1 hx) τ hτ hτP
    rw [hv0] at this; exact this
  refine ⟨τ, hτ, C.vl Q0 τ, hτu, hQU, (exists_place_above₆ Q0 hQ0).2, fun x hx => ⟨(exists_place_above₆ x hx).1, ?_, ?_⟩⟩
  · intro hne
    have hvx : C.vl x τ ≠ 0 := by
      intro h0; apply hne; exact huP x (hx.trans hP0.symm) (by rw [h0, hv0])
    exact valuation_eq_one_of_valuation_sub_algebraMap_lt_one x hvx (C.valuation_sub_placeValue_lt_one_of_mem hF hΩ x (exists_place_above₆ x hx).1)
  · intro hne
    have hvx : C.vl x τ - C.vl Q0 τ ≠ 0 := by
      intro h0; apply hne; exact huQ x (hx.trans hQ0.symm) (sub_eq_zero.1 h0)
    apply valuation_eq_one_of_valuation_sub_algebraMap_lt_one x hvx
    have e : τ - algebraMap Ω C.F (C.vl Q0 τ) - algebraMap Ω C.F (C.vl x τ - C.vl Q0 τ) =
        τ - algebraMap Ω C.F (C.vl x τ) := by rw [map_sub]; ring
    rw [e]; exact C.valuation_sub_placeValue_lt_one_of_mem hF hΩ x (exists_place_above₆ x hx).1

end PadicSections.G.ThetaVarieties
