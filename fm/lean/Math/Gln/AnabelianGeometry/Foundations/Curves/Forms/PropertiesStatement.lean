import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace FormFreeSpanning

def FreeOverSeparableClosure : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (n : ℕ) (x : Fin n → (Cv.curveAlgebraicBaseChange k C).F),
    (∀ i, x i ∈ C.FunctionSubfieldOver ((separableClosure K k).map (IsScalarTower.toAlgHom K k Ω))) →
    (∀ c : Fin n → k, (∀ i, c i ∈ (separableClosure K k).toSubfield) → ∑ i, c i • x i = 0 →
      ∀ i, c i = 0) → LinearIndependent Ω x

def SpanningAtRationalPoints : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ V : (Cv.curveAlgebraicBaseChange k C).CurvePlace₂, (Cv.curveAlgebraicBaseChange k C).IsRationalPointOver (k0 k k Ω) V → ∀ h ∈ (Cv.curveAlgebraicBaseChange k C).FunctionSubfieldOver (k0 k k Ω), h ∈ V.1 →
    ∃ (n : ℕ) (c : Fin n → k) (f : Fin n → (Cv.curveAlgebraicBaseChange k C).F),
      (∀ i, f i ∈ C.FunctionSubfieldOver ((separableClosure K k).map (IsScalarTower.toAlgHom K k Ω)) ∧ f i ∈ V.1) ∧
      h = ∑ i, c i • f i

end FormFreeSpanning

open FormFreeSpanning in
theorem curveForm_properties_of_free_of_spanning (h3 : FreeOverSeparableClosure) (h4 : SpanningAtRationalPoints) : FmG := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC
  refine ⟨?_, ?_, fun n x hx hc => h3 p K k Ω hp hU C hC n x hx hc,
    fun V hV h hh hV1 => h4 p K k Ω hp hU C hC V hV h hh hV1⟩
  · rintro _ ⟨c, hc, rfl⟩
    apply Subfield.subset_closure
    right
    exact ⟨algebraMap k Ω c, ⟨c, hc, rfl⟩, rfl⟩
  · have hsub : ∀ y ∈ ((separableClosure K k).map (IsScalarTower.toAlgHom K k Ω) : Set Ω),
        y ∈ (k0 K k Ω : Set Ω) := by
      rintro _ ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
    have hFLmono : C.FunctionSubfieldOver ((separableClosure K k).map (IsScalarTower.toAlgHom K k Ω)) ≤ C.FunctionSubfieldOver (k0 K k Ω) := by
      unfold Cv.FunctionSubfieldOver
      apply Subfield.closure_mono
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨y, hsub y hy, rfl⟩
    have hkk : ∀ y : Ω, y ∈ (k0 K k Ω : Set Ω) ↔ y ∈ (k0 k k Ω : Set Ω) := by
      intro y; constructor <;> rintro ⟨s, rfl⟩ <;> exact ⟨s, rfl⟩
    apply le_antisymm
    · rw [Subfield.closure_le]
      rintro x (hx | hx)
      · exact Subfield.subset_closure (Or.inr hx)
      · exact Subfield.subset_closure (Or.inl (hFLmono hx))
    · refine Subfield.closure_le.2 ?_
      have key : ∀ z ∈ C.FunctionSubfieldOver (k0 K k Ω), z ∈ Subfield.closure
          ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪
            (C.FunctionSubfieldOver ((separableClosure K k).map (IsScalarTower.toAlgHom K k Ω)) : Set C.F)) := by
        intro z hz
        unfold Cv.FunctionSubfieldOver at hz
        refine (Subfield.closure_le.2 ?_) hz
        rintro x (hx | ⟨y, hy, rfl⟩)
        · apply Subfield.subset_closure
          right
          apply Subfield.subset_closure
          exact Or.inl hx
        · apply Subfield.subset_closure
          left
          exact ⟨y, (hkk y).1 hy, rfl⟩
      rintro x (hx | hx)
      · exact key x hx
      · exact Subfield.subset_closure (Or.inl hx)

end PadicSections.G.Mv
