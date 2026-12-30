import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.Defs
import Gln.AnabelianGeometry.Foundations.Assembly.Ultraproduct.ConstantExtension

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

variable {k L κ F : Type} [Field k] [Field L] [Algebra k L] [Field κ] [Field F] [Algebra k κ]
  [Algebra κ F] [Algebra L F]

def compositeConstantAlgebra : Algebra k F := ((algebraMap κ F).comp (algebraMap k κ)).toAlgebra

theorem isScalarTower_constants_compositeConstantAlgebra : @IsScalarTower k κ F _ _ (compositeConstantAlgebra (κ := κ)).toSMul := by
  letI := compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem isScalarTower_functionField_compositeConstantAlgebra (hF : IsConstantCompositum k L κ F) : @IsScalarTower k L F _ _ (compositeConstantAlgebra (κ := κ)).toSMul := by
  letI := compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  exact IsScalarTower.of_algebraMap_eq (fun a => (hF.2.2.1 a).symm)

theorem exists_transcendental_algebraMap_compositum [IsAlgClosed κ] (hF : IsConstantCompositum k L κ F) : ∃ t : L, Transcendental κ (algebraMap L F t) := by
  by_contra h
  push Not at h
  obtain ⟨-, ⟨x, hx, -⟩, hcl⟩ := hF.2.1
  have hadj : IntermediateField.adjoin κ (Set.range (algebraMap L F)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ (⊤ : Subfield F) := trivial
    rw [← hF.2.2.2] at hz
    have hle : Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) ≤
        (IntermediateField.adjoin κ (Set.range (algebraMap L F))).toSubfield := by
      rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
      · exact IntermediateField.algebraMap_mem _ c
    exact hle hz
  have halg : Algebra.IsAlgebraic κ (IntermediateField.adjoin κ (Set.range (algebraMap L F))) := by
    apply IntermediateField.isAlgebraic_adjoin
    rintro _ ⟨a, rfl⟩
    exact (not_not.mp (h a)).isIntegral
  have hxa : IsAlgebraic κ x := by
    have hx' : x ∈ IntermediateField.adjoin κ (Set.range (algebraMap L F)) := by rw [hadj]; trivial
    have := halg.isAlgebraic (⟨x, hx'⟩ : IntermediateField.adjoin κ (Set.range (algebraMap L F)))
    exact (IsAlgebraic.algebraMap this : IsAlgebraic κ ((⟨x, hx'⟩ : IntermediateField.adjoin κ _) : F))
  exact hx hxa

theorem isModel_of_isConstantCompositum [IsAlgClosed k] [IsAlgClosed κ] [Algebra k F] [IsScalarTower k κ F]
    [IsScalarTower k L F] (hF : IsConstantCompositum k L κ F) : UltralimitFunctionField.IsModel k κ L F := by
  refine ⟨inferInstance, inferInstance, hF.1, hF.2.1, ?_, exists_transcendental_algebraMap_compositum hF⟩
  rw [eq_top_iff]
  intro z _
  have hz : z ∈ (⊤ : Subfield F) := trivial
  rw [← hF.2.2.2] at hz
  have hle : Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) ≤
      (IntermediateField.adjoin κ (Set.range (algebraMap L F))).toSubfield := by
    rw [Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    · exact IntermediateField.algebraMap_mem _ c
  exact hle hz

theorem linearIndependent_constantExtension [IsAlgClosed k] [IsAlgClosed κ] (hF : IsConstantCompositum k L κ F) (ι : Type) (b : ι → L)
    (hb : LinearIndependent k b) : LinearIndependent κ (fun i => algebraMap L F (b i)) := by
  letI := compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_constants_compositeConstantAlgebra (k := k) (κ := κ) (F := F)
  haveI := isScalarTower_functionField_compositeConstantAlgebra hF
  exact linearIndependent_algebraMap_model (isModel_of_isConstantCompositum hF) ι b hb

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
