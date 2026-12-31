import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.Part01
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem pt_or_gp (hPv : PlaceDivisorSecondStatement) (hGv : GenericValuesStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (V : C.CurvePlace₂) : C.IsRationalPointOver (k0 K k Ω) V ∨ C.IsGenericPointOver (k0 K k Ω) V := by
  by_cases hg : C.IsGenericPointOver (k0 K k Ω) V
  · exact Or.inr hg
  left
  have hL := baseConstantField_closed_of_universal hU
  rw [hPv p K k Ω hp hU C hC (k0 K k Ω) V]
  intro f hf hfV
  have hG := (hGv p K k Ω hp hU C hC (k0 K k Ω)).2 V
  have halg := hG.2.2.1 hg (C.vl V f)
    (IntermediateField.subset_adjoin _ _ (Or.inr ⟨f, Subfield.subset_closure (Or.inl hf), hfV, rfl⟩))
  exact PadicSections.G.BaseAlgebraicClosureImage.mem_of_int (k0 K k Ω) hL.1 halg.isIntegral

end PadicSections.G.Mv
