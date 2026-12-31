import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LogarithmicDerivative.FormWithPrescribedPoles
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Main
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem functionsOver_mono {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L L' : IntermediateField K Ω} (h : L ≤ L') : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' := by
  unfold Cv.FunctionSubfieldOver
  exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))

theorem pointOver_mono (hPv : PlaceDivisorSecondStatement) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) {L L' : IntermediateField K Ω} (h : L ≤ L')
    (V : C.CurvePlace₂) (hV : C.IsRationalPointOver L V) : C.IsRationalPointOver L' V :=
  (hPv p K k Ω hp hU C hC L' V).2 fun f hf hfV => h ((hPv p K k Ω hp hU C hC L V).1 hV f hf hfV)

theorem residue_mem_of_rationalPoint (hCa0 : CartierOperatorStatement) (hDe2 : DerivationStatementTwo) (p : ℕ) (K k Ω : Type) [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (L : IntermediateField K Ω)
    (V : C.CurvePlace₂) (hV : C.IsRationalPointOver L V) (w : C.F) (hw : w ∈ C.FunctionSubfieldOver L) : Δ.rs V w ∈ L := by
  obtain ⟨τ, hτ, hu⟩ := hV.1
  rw [((hCa0 p K k Ω hp hU C hC Δ).2.2.2.2.2.2 V w).2 τ hu]
  have hd : Δ.dr τ ∈ C.FunctionSubfieldOver L := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 L).2 τ hτ
  have hf : w / Δ.dr τ ∈ C.FunctionSubfieldOver L := div_mem hw hd
  exact (Jp_of_Cf laurentExpansion_Cf_holds p K k Ω hp hU C hC L 0 (by simp)).2.1 V τ _ 1 hV hτ hu hf

theorem residueMemFieldOfDefinition_of_cartier (hPv : PlaceDivisorSecondStatement) (hCa0 : CartierOperatorStatement) (hDe2 : DerivationStatementTwo) : ResidueMemFieldOfDefinition := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ E₁ hk ξ hξ w hw
  unfold CoordinateDerivation₂.pr Finsupp.sum
  refine sum_mem fun V hV => ?_
  have hne : ξ V ≠ 0 := Finsupp.mem_support_iff.1 hV
  have h0 := (hξ V).2 hne
  have h1 : C.IsRationalPointOver E₁ V := pointOver_mono hPv p K k Ω hp hU C hC hk V h0
  exact residue_mem_of_rationalPoint hCa0 hDe2 p K k Ω hp hU C hC Δ E₁ V h1 _
    (mul_mem (functionsOver_mono C hk (hξ V).1) hw)

end PadicSections.G.Mv
