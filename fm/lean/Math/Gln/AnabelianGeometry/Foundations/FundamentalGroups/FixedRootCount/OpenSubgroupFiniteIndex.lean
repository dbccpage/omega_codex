import Mathlib

namespace PadicSections
namespace G

variable {F A : Type} [Field F] [Field A] [Algebra F A]

theorem exists_normal_fixingSubgroup_le [IsAlgClosed A] [Algebra.IsAlgebraic F A]
    (U : Subgroup (A ≃ₐ[F] A)) (hU : IsOpen (U : Set (A ≃ₐ[F] A))) :
    ∃ E : IntermediateField F A, FiniteDimensional F E ∧ Normal F E ∧ E.fixingSubgroup ≤ U := by
  have : IsAlgClosure F A := ⟨inferInstance, inferInstance⟩
  have : Normal F A := IsAlgClosure.normal F A
  obtain ⟨E, hEf, hEU⟩ := (krullTopology_mem_nhds_one_iff F A _).1 (hU.mem_nhds U.one_mem)
  refine ⟨IntermediateField.normalClosure F E A, inferInstance, inferInstance, ?_⟩
  intro σ hσ
  apply hEU
  exact (IntermediateField.fixingSubgroup_antitone (IntermediateField.le_normalClosure E)) hσ

theorem finiteIndex_of_isOpen_algEquiv [IsAlgClosed A] [Algebra.IsAlgebraic F A]
    (U : Subgroup (A ≃ₐ[F] A)) (hU : IsOpen (U : Set (A ≃ₐ[F] A))) : U.FiniteIndex := by
  obtain ⟨E, hEf, hEn, hEU⟩ := exists_normal_fixingSubgroup_le U hU
  have : IsAlgClosure F A := ⟨inferInstance, inferInstance⟩
  have : Normal F A := IsAlgClosure.normal F A
  have hk : (AlgEquiv.restrictNormalHom (F := F) (K₁ := A) E).ker = E.fixingSubgroup :=
    IntermediateField.restrictNormalHom_ker E
  have : (AlgEquiv.restrictNormalHom (F := F) (K₁ := A) E).ker.FiniteIndex := inferInstance
  rw [hk] at this
  exact Subgroup.finiteIndex_of_le hEU

end G
end PadicSections
