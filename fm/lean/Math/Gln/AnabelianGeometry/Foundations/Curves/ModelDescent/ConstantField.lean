import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelDescent.Reduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ConstantFieldComparison

theorem cl_eq {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (C : Cv k Ω) (F₁ : Subfield C.F)
    (hF2 : Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪ (F₁ : Set C.F)) =
      C.FunctionSubfieldOver (k0 k k Ω)) (S : Set Ω) (hS : (k0 k k Ω : Set Ω) ⊆ S) :
    Subfield.closure ((F₁ : Set C.F) ∪ algebraMap Ω C.F '' S) =
      Subfield.closure ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' S) := by
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro y (hy | hy)
    · have h1 : y ∈ C.FunctionSubfieldOver (k0 k k Ω) := by
        rw [← hF2]; exact Subfield.subset_closure (Or.inr hy)
      refine Subfield.closure_mono ?_ h1
      exact Set.union_subset_union le_rfl (Set.image_mono hS)
    · exact Subfield.subset_closure (Or.inr hy)
  · rw [Subfield.closure_le]
    rintro y (hy | hy)
    · have h1 : y ∈ C.FunctionSubfieldOver (k0 k k Ω) := Subfield.subset_closure (Or.inl hy)
      rw [← hF2] at h1
      refine Subfield.closure_mono ?_ h1
      rw [Set.union_comm]
      exact Set.union_subset_union le_rfl (Set.image_mono hS)
    · exact Subfield.subset_closure (Or.inr hy)

theorem k0_set (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] : (k0 K k Ω : Set Ω) = (k0 k k Ω : Set Ω) := by
  ext x
  simp [k0]

theorem dnR : CurveDescentToBase.DnR := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU hU' hK C hC F₁ hF v _ s u rd rp
  have h : (Cv.dn K C F₁ v).FunctionSubfieldOver (k0 K k Ω) = C.FunctionSubfieldOver (k0 k k Ω) := by
    show Subfield.closure ((F₁ : Set C.F) ∪ algebraMap Ω C.F '' (k0 K k Ω : Set Ω)) =
      Subfield.closure ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' (k0 k k Ω : Set Ω))
    rw [k0_set]
    exact cl_eq C F₁ hF.2.1 _ le_rfl
  unfold Cv.IsCurveReductionAlong
  rw [h]
  exact Iff.rfl

end ConstantFieldComparison

end PadicSections.G.Mv
