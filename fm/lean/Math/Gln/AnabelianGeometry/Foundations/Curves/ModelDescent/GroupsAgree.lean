import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelDescent.ClosedSetsAgree

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace DivisorFieldComparison

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem functionsOver_descent_eq (C : Cv k Ω) (F₁ : Subfield C.F) (hF : IsFormOver₂ C (algebraMap K k).fieldRange F₁)
    (v : C.CurvePlace₂) (E : IntermediateField k Ω) :
    (Cv.dn K C F₁ v).FunctionSubfieldOver (E.restrictScalars K) = C.FunctionSubfieldOver E := by
  have hk : (k0 k k Ω : Set Ω) ⊆ (E : Set Ω) := by
    rintro _ ⟨c, rfl⟩
    exact E.algebraMap_mem c
  show Subfield.closure ((F₁ : Set C.F) ∪ algebraMap Ω C.F '' ((E.restrictScalars K : IntermediateField K Ω) : Set Ω)) =
    Subfield.closure ((C.F₀ : Set C.F) ∪ algebraMap Ω C.F '' (E : Set Ω))
  rw [IntermediateField.coe_restrictScalars]
  exact ConstantFieldComparison.cl_eq C F₁ hF.2.1 _ hk

theorem pt_iff (C : Cv k Ω) (F₁ : Subfield C.F) (hF : IsFormOver₂ C (algebraMap K k).fieldRange F₁)
    (v : C.CurvePlace₂) (E : IntermediateField k Ω) (V : C.CurvePlace₂) :
    (Cv.dn K C F₁ v).IsRationalPointOver (E.restrictScalars K) V ↔ C.IsRationalPointOver E V := by
  unfold Cv.IsRationalPointOver
  rw [functionsOver_descent_eq C F₁ hF v E]
  simp only [IntermediateField.mem_restrictScalars]
  exact Iff.rfl

theorem ovr_dn_restrictScalars_iff (C : Cv k Ω) (F₁ : Subfield C.F) (hF : IsFormOver₂ C (algebraMap K k).fieldRange F₁)
    (v : C.CurvePlace₂) (E : IntermediateField k Ω) (U : Submodule Ω C.F) :
    (Cv.dn K C F₁ v).IsSpannedOverSubfield (E.restrictScalars K) U ↔ C.IsSpannedOverSubfield E U := by
  unfold Cv.IsSpannedOverSubfield
  rw [functionsOver_descent_eq C F₁ hF v E]
  exact Iff.rfl

theorem grp (hRa : PlaceDivisorFifthStatement) (hPv : PlaceDivisorSecondStatement) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hU' : IsUniversalDomain p k k Ω)
    (C : Cv k Ω) (hC : C.IsCurveModel) (F₁ : Subfield C.F) (hF : IsFormOver₂ C (algebraMap K k).fieldRange F₁)
    (v : C.CurvePlace₂) (hM : (Cv.dn K C F₁ v).IsCurveModel) (E : IntermediateField k Ω) :
    ∃ G : AddSubgroup C.Dv,
      (∀ D : C.Dv, D ∈ RationallySpannedDivisors (Cv.dn K C F₁ v) (E.restrictScalars K) ↔ D ∈ G) ∧
      (∀ D : C.Dv, D ∈ RationallySpannedDivisors C E ↔ D ∈ G) ∧
      (∀ X ∈ B.DegreeZeroDivisors Ω C.F, (Cv.dn K C F₁ v).fl X ≤ E.restrictScalars K ↔
        ∃ y ∈ B.Prin Ω C.F, X + y ∈ G) ∧
      (∀ X ∈ B.DegreeZeroDivisors Ω C.F, C.fl X ≤ E ↔ ∃ y ∈ B.Prin Ω C.F, X + y ∈ G) := by
  obtain ⟨G₁, hG₁, hG₁pt, hG₁fl⟩ := hRa p K k Ω hp hU (Cv.dn K C F₁ v) hM (E.restrictScalars K)
  obtain ⟨G₂, hG₂, hG₂pt, hG₂fl⟩ := hRa p k k Ω hp hU' C hC E
  have hinf : C.IsRationalPointOver E C.inf := (hPv p k k Ω hp hU' C hC E C.inf).2 fun f hf hfV =>
    (bot_le : (⊥ : IntermediateField k Ω) ≤ E)
      ((hPv p k k Ω hp hU' C hC ⊥ C.inf).1 hC.2.2.2.2.2.2.2.1 f hf hfV)
  have hvE : (Cv.dn K C F₁ v).IsRationalPointOver (E.restrictScalars K) v :=
    (hPv p K k Ω hp hU (Cv.dn K C F₁ v) hM _ v).2 fun f hf hfV =>
      (bot_le : (⊥ : IntermediateField K Ω) ≤ E.restrictScalars K)
        ((hPv p K k Ω hp hU (Cv.dn K C F₁ v) hM ⊥ v).1 hM.2.2.2.2.2.2.2.1 f hf hfV)
  have hi1 : C.pnt C.inf ∈ G₁ := hG₁pt C.inf ((pt_iff C F₁ hF v E C.inf).2 hinf)
  have hv2 : C.pnt v ∈ G₂ := hG₂pt v ((pt_iff C F₁ hF v E v).1 hvE)
  have hG₁' : ∀ D : C.Dv, D ∈ G₁ ↔ ∀ N : ℤ, C.IsSpannedOverSubfield E (B.LSp (D + N • C.pnt v)) := fun D =>
    (hG₁ D).trans (forall_congr' fun N => ovr_dn_restrictScalars_iff C F₁ hF v E _)
  have hG₂' : ∀ D : C.Dv, D ∈ G₂ ↔ ∀ N : ℤ, C.IsSpannedOverSubfield E (B.LSp (D + N • C.pnt C.inf)) := hG₂
  have h12 : ∀ D : C.Dv, D ∈ G₁ ↔ D ∈ G₂ := by
    intro D
    constructor
    · intro hD
      refine (hG₂' D).2 fun N => ?_
      have h1 : D + N • C.pnt C.inf ∈ G₁ := G₁.add_mem hD (G₁.zsmul_mem hi1 N)
      simpa using (hG₁' _).1 h1 0
    · intro hD
      refine (hG₁' D).2 fun N => ?_
      have h1 : D + N • C.pnt v ∈ G₂ := G₂.add_mem hD (G₂.zsmul_mem hv2 N)
      simpa using (hG₂' _).1 h1 0
  refine ⟨G₂, fun D => ?_, fun D => (hG₂ D).symm, fun X hX => ?_, fun X hX => (hG₂fl X hX).1⟩
  · exact (hG₁ D).symm.trans (h12 D)
  · exact (hG₁fl X hX).1.trans (exists_congr fun y => and_congr Iff.rfl (h12 _))

theorem dnGl_of (hRa : PlaceDivisorFifthStatement) (hPv : PlaceDivisorSecondStatement) : DivisorFieldAgreement.DnGl := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU hU' hK C hC F₁ hF v hM E
  obtain ⟨G, h1, h2, -, -⟩ := grp hRa hPv hp hU hU' C hC F₁ hF v hM E
  ext D
  exact (h1 D).trans (h2 D).symm

theorem divisorFieldsAgree_of (hRa : PlaceDivisorFifthStatement) (hPv : PlaceDivisorSecondStatement) : DivisorFieldAgreement.DivisorFieldsAgree := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU hU' hK C hC F₁ hF v hM E X hX
  obtain ⟨G, -, -, h3, h4⟩ := grp hRa hPv hp hU hU' C hC F₁ hF v hM E
  exact (h3 X hX).trans (h4 X hX).symm

end DivisorFieldComparison

end PadicSections.G.Mv
