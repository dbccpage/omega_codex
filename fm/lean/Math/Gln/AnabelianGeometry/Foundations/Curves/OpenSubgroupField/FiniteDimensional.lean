import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.Basic
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Galois
import Gln.AnabelianGeometry.Foundations.Curves.OpenSubgroupField.Algebraic

noncomputable section
namespace PadicSections
namespace G

section
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}
  {H : Subgroup (Gal ka K l)} {k : Type} [Field k] [Algebra k (FixedFieldInfDelta H)]

theorem intermediateField_fg_of_finiteDimensional₂ {F E : Type} [Field F] [Field E] [Algebra F E] (S : IntermediateField F E)
    [FiniteDimensional F S] : S.FG :=
  IntermediateField.fg_of_fg_toSubalgebra S
    (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite F S))))

def constantFieldExtension₂ (ka K : Type) [Finite ka] [Field K] (l : ℕ) : IntermediateField K (M ka K l) :=
  IntermediateField.adjoin K {x : M ka K l | IsConstM x}

theorem constantFieldExtension_le_fixedField : constantFieldExtension₂ ka K l ≤ FixedFieldInfDelta H := by
  rw [constantFieldExtension₂, IntermediateField.adjoin_le_iff]
  intro x hx
  rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
  intro g hg
  exact (Subgroup.mem_inf.1 hg).2 x hx

theorem finiteDimensional_extendScalars_constantFieldExtension (hH : IsOpenSub H) :
    FiniteDimensional (constantFieldExtension₂ ka K l)
      (IntermediateField.extendScalars (constantFieldExtension_le_fixedField (H := H))) := by
  haveI : IsGalois K (M ka K l) := ksGalois l ka K
  obtain ⟨E, hEfin, hEH⟩ := (krullTopology_mem_nhds_one_iff K (M ka K l) (H : Set _)).1
    (hH.mem_nhds H.one_mem)
  obtain ⟨s, hsfin, hsE⟩ := IntermediateField.fg_def.1 (intermediateField_fg_of_finiteDimensional₂ E)
  haveI := hsfin.to_subtype
  set C := constantFieldExtension₂ ka K l
  let F' : IntermediateField C (M ka K l) := IntermediateField.adjoin C s
  haveI : FiniteDimensional C F' := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsIntegral.isIntegral (R := K) x).tower_top)
  have hLF : IntermediateField.extendScalars (constantFieldExtension_le_fixedField (H := H)) ≤ F' := by
    intro x hx
    rw [IntermediateField.mem_extendScalars] at hx
    have : x ∈ F'.restrictScalars K := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (F'.restrictScalars K),
        IntermediateField.mem_fixedField_iff]
      intro g hg
      refine (IntermediateField.mem_fixedField_iff _ _).1 hx g (Subgroup.mem_inf.2 ⟨?_, ?_⟩)
      · apply hEH
        rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
        intro y hy
        apply (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg
        rw [← hsE] at hy
        revert y
        rw [← SetLike.le_def, IntermediateField.adjoin_le_iff]
        intro y hy'
        exact IntermediateField.subset_adjoin C s hy'
      · intro y hy
        apply (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg
        exact F'.algebraMap_mem ⟨y, IntermediateField.subset_adjoin K _ hy⟩
    exact this
  exact Submodule.finiteDimensional_of_le (S₂ := F'.toSubalgebra.toSubmodule)
    (S₁ := (IntermediateField.extendScalars (constantFieldExtension_le_fixedField (H := H))).toSubalgebra.toSubmodule) hLF

end

end G
end PadicSections
