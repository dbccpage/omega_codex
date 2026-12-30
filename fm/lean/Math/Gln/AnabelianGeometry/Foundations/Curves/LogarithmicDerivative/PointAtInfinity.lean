import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.Residue
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.ResidueRationality
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.LocalEquations

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem curve_vl_eq_of_valuation_sub_lt_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {V : C.CurvePlace₂}
    {f : C.F} {a : Ω} (h : V.1.valuation (f - algebraMap Ω C.F a) < 1) : C.vl V f = a := by
  have hex : ∃ a : Ω, V.1.valuation (f - algebraMap Ω C.F a) < 1 := ⟨a, h⟩
  unfold Cv.vl
  rw [dif_pos hex]
  have h' := Classical.choose_spec hex
  set a' := Classical.choose hex
  by_contra hne
  have hc : a' - a ≠ 0 := sub_ne_zero.2 hne
  have e : algebraMap Ω C.F (a' - a) = (f - algebraMap Ω C.F a) - (f - algebraMap Ω C.F a') := by
    rw [map_sub]; ring
  have hlt : V.1.valuation (algebraMap Ω C.F (a' - a)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h h')
  have h1 : V.1.valuation (algebraMap Ω C.F (a' - a)) ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 _)
  have h2 : V.1.valuation (algebraMap Ω C.F (a' - a)⁻¹) ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap Ω C.F (a' - a)) * V.1.valuation (algebraMap Ω C.F (a' - a)⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  have h4 : 1 ≤ V.1.valuation (algebraMap Ω C.F (a' - a)) := by
    calc (1 : _) = V.1.valuation (algebraMap Ω C.F (a' - a)) *
          V.1.valuation (algebraMap Ω C.F (a' - a)⁻¹) := h3.symm
      _ ≤ V.1.valuation (algebraMap Ω C.F (a' - a)) * 1 := by gcongr
      _ = V.1.valuation (algebraMap Ω C.F (a' - a)) := mul_one _
  exact absurd hlt (not_lt.2 h4)

theorem residue_mem_of_rationalPoint₂ (hDe2 : DerivationStatementTwo) (hCa0 : CartierOperatorStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (L : IntermediateField K Ω)
    {V : C.CurvePlace₂} (hV : C.IsRationalPointOver L V) {y : C.F} (hy : y ∈ C.FunctionSubfieldOver L) : Δ.rs V y ∈ L := by
  obtain ⟨τ, hτL, hτu⟩ := hV.1
  rw [((hCa0 p K k Ω hp hU C hC Δ).2.2.2.2.2.2 V y).2 τ hτu]
  have hd : Δ.dr τ ∈ C.FunctionSubfieldOver L := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 L).2 τ hτL
  have hJ := (Jp_of_Cf laurentExpansion_Cf_holds p K k Ω hp hU C hC L 0 (by simp)).2.1
  exact hJ V τ (y / Δ.dr τ) 1 hV hτL hτu (Subfield.div_mem _ hy hd)

theorem rationalPoint_infinity {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (L : IntermediateField K Ω) : C.IsRationalPointOver L C.inf := by
  have hPt : C.IsRationalPointOver ⊥ C.inf := hC.2.2.2.2.2.2.2.1
  have h1 := (placeDivisorSecondStatement_holds p K k Ω hp hU C hC ⊥ C.inf).1 hPt
  exact (placeDivisorSecondStatement_holds p K k Ω hp hU C hC L C.inf).2
    (fun f hf hfV => (bot_le : (⊥ : IntermediateField K Ω) ≤ L) (h1 f hf hfV))

end PadicSections.G.Mv
