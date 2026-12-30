import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Reduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AlgebraicBaseChange.Automorphisms

noncomputable section

open Classical

namespace PadicSections.G.PointsUnderBaseChange

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.BaseChangeConstants PadicSections.G.JacobianBaseChangeParts

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem rationalFunctionField_baseChange (C : Cv K Ω) (L : IntermediateField k Ω) :
    (Cv.curveAlgebraicBaseChange k C).FunctionSubfieldOver L = C.FunctionSubfieldOver (L.restrictScalars K) := by
  apply le_antisymm
  · apply Subfield.closure_le.2
    rintro x (hx | hx)
    · have h1 : C.FunctionSubfieldOver (k0 K k Ω) ≤ C.FunctionSubfieldOver (L.restrictScalars K) := by
        apply Subfield.closure_le.2
        rintro y (hy | ⟨a, ha, rfl⟩)
        · exact Subfield.subset_closure (Or.inl hy)
        · exact Subfield.subset_closure (Or.inr ⟨a, base_field_le_restrictScalars L ha, rfl⟩)
      exact h1 hx
    · exact Subfield.subset_closure (Or.inr hx)
  · apply Subfield.closure_le.2
    rintro x (hx | hx)
    · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inl hx)))
    · exact Subfield.subset_closure (Or.inr hx)

theorem pt_up (C : Cv K Ω) (L : IntermediateField k Ω) (V : C.CurvePlace₂) :
    (Cv.curveAlgebraicBaseChange k C).IsRationalPointOver L V ↔ C.IsRationalPointOver (L.restrictScalars K) V := by
  unfold Cv.IsRationalPointOver
  rw [rationalFunctionField_baseChange]
  exact Iff.rfl

theorem rationalFunctionField_baseChange_constants (C : Cv K Ω) : (Cv.curveAlgebraicBaseChange k C).FunctionSubfieldOver (k0 k k Ω) = C.FunctionSubfieldOver (k0 K k Ω) := by
  rw [rationalFunctionField_baseChange, restrictScalars_base_field]

theorem pt_k0 (C : Cv K Ω) (V : C.CurvePlace₂) : (Cv.curveAlgebraicBaseChange k C).IsRationalPointOver (k0 k k Ω) V ↔ C.IsRationalPointOver (k0 K k Ω) V := by
  rw [pt_up, restrictScalars_base_field]

theorem linkPassesToConstantExtension_holds : LinkPassesToConstantExtension := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC g Fk _ _ j e hL
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hL
  refine ⟨h1, h2, ?_, h4, fun V => ?_, h6, h7⟩
  · rw [rationalFunctionField_baseChange_constants]; exact h3
  · exact (pt_k0 C V).trans (h5 V)

end PadicSections.G.PointsUnderBaseChange
