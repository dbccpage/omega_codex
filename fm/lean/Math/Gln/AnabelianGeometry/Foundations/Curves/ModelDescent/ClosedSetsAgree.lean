import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelDescent.ConstantField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace DivisorFieldAgreement

def DnGl : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω → IsSepClosed K →
  ∀ C : Cv k Ω, C.IsCurveModel → ∀ F₁ : Subfield C.F, IsFormOver₂ C (algebraMap K k).fieldRange F₁ →
  ∀ v : C.CurvePlace₂, (Cv.dn K C F₁ v).IsCurveModel → ∀ E : IntermediateField k Ω,
    RationallySpannedDivisors (Cv.dn K C F₁ v) (E.restrictScalars K) = RationallySpannedDivisors C E

def DivisorFieldsAgree : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω → IsSepClosed K →
  ∀ C : Cv k Ω, C.IsCurveModel → ∀ F₁ : Subfield C.F, IsFormOver₂ C (algebraMap K k).fieldRange F₁ →
  ∀ v : C.CurvePlace₂, (Cv.dn K C F₁ v).IsCurveModel → ∀ E : IntermediateField k Ω,
    ∀ X ∈ B.DegreeZeroDivisors Ω C.F, (Cv.dn K C F₁ v).fl X ≤ E.restrictScalars K ↔ C.fl X ≤ E

theorem adj_eq {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (T : Set Ω) (hT : ∀ c : k, algebraMap k Ω c ∈ T) :
    (IntermediateField.adjoin K T : Set Ω) = (IntermediateField.adjoin k T : Set Ω) := by
  apply le_antisymm
  · intro x hx
    have h : IntermediateField.adjoin K T ≤ (IntermediateField.adjoin k T).restrictScalars K :=
      IntermediateField.adjoin_le_iff.2 fun y hy => IntermediateField.subset_adjoin k T hy
    exact h hx
  · intro x hx
    let X : IntermediateField k Ω := (IntermediateField.adjoin K T).toSubfield.toIntermediateField
      fun c => IntermediateField.subset_adjoin K T (hT c)
    have h : IntermediateField.adjoin k T ≤ X :=
      IntermediateField.adjoin_le_iff.2 fun y hy => IntermediateField.subset_adjoin K T hy
    exact h hx

theorem dnE_of (hGl : DnGl) (hFl : DivisorFieldsAgree) : CurveDescentToBase.DnE := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU hU' hK C hC F₁ hF v hv E
  have hk : (k0 k k Ω : Set Ω) ⊆ (E : Set Ω) := by
    rintro _ ⟨c, rfl⟩
    exact E.algebraMap_mem c
  have hFL : (Cv.dn K C F₁ v).FunctionSubfieldOver (E.restrictScalars K) = C.FunctionSubfieldOver E := by
    show Subfield.closure ((F₁ : Set C.F) ∪ algebraMap Ω C.F '' ((E.restrictScalars K : IntermediateField K Ω) : Set Ω)) =
      Subfield.closure ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' (E : Set Ω))
    rw [IntermediateField.coe_restrictScalars]
    exact ConstantFieldComparison.cl_eq C F₁ hF.2.1 _ hk
  refine ⟨hFL, hGl p K k Ω hp hU hU' hK C hC F₁ hF v hv E,
    hFl p K k Ω hp hU hU' hK C hC F₁ hF v hv E, fun P => ⟨?_, ?_, ?_⟩⟩
  · show (IntermediateField.adjoin K (((E.restrictScalars K : IntermediateField K Ω) : Set Ω) ∪
        {a | ∃ f ∈ (Cv.dn K C F₁ v).FunctionSubfieldOver (E.restrictScalars K), f ∈ P.1 ∧ a = C.vl P f}) : Set Ω) =
      (IntermediateField.adjoin k ((E : Set Ω) ∪ {a | ∃ f ∈ C.FunctionSubfieldOver E, f ∈ P.1 ∧ a = C.vl P f}) : Set Ω)
    rw [hFL, IntermediateField.coe_restrictScalars]
    exact adj_eq _ fun c => Or.inl (E.algebraMap_mem c)
  · unfold Cv.IsGenericPointOver
    rw [hFL, IntermediateField.coe_restrictScalars]
    simp only [IntermediateField.mem_restrictScalars]
    exact Iff.rfl
  · unfold Cv.IsRationalPointOver
    rw [hFL]
    simp only [IntermediateField.mem_restrictScalars]
    exact Iff.rfl

end DivisorFieldAgreement

end PadicSections.G.Mv
