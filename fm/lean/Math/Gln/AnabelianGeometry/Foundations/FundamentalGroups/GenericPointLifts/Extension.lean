import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.NormalAutomorphismExtension
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem towerAutomorphismExtends_main : TowerAutomorphismExtends := by
  intro k L A _ _ _ _ _ l S hA hLA
  haveI : IsAlgClosed A := hA
  haveI : Algebra.IsAlgebraic L A := hLA
  haveI : IsAlgClosure L A := ⟨‹_›, inferInstance⟩
  haveI : Normal L A := IsAlgClosure.normal L A
  haveI : IsGalois L (twT k L A l S) := twT_isGalois k L A l S
  refine ⟨fun g => ⟨g.liftNormal A, fun y => (g.liftNormal_commutes A y).symm⟩, fun Vg hVg => ?_⟩
  obtain ⟨E, hEfin, hEn, hEsub⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal L A (Vg : Set (A ≃ₐ[L] A))).1
      (hVg.mem_nhds Vg.one_mem)
  haveI := hEfin
  haveI := hEn
  let T := twT k L A l S
  let I : IntermediateField L A := E ⊓ T
  have hIE : I ≤ E := inf_le_left
  have hIT : I ≤ T := inf_le_right
  haveI : FiniteDimensional L I :=
    LinearEquiv.finiteDimensional (IntermediateField.restrictAlgEquiv hIE).symm.toLinearEquiv
  let K : IntermediateField L T := IntermediateField.restrict hIT
  haveI : FiniteDimensional L K :=
    LinearEquiv.finiteDimensional (IntermediateField.restrictAlgEquiv hIT).toLinearEquiv
  refine ⟨(K.fixingSubgroup : Set (towerGaloisGroup₂ k L A l S)), K.fixingSubgroup_isOpen,
    K.fixingSubgroup.one_mem, fun g hg => ?_⟩
  have hg' : ∀ t : T, (t : A) ∈ E → g t = t := fun t ht =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg t
      ((IntermediateField.mem_restrict hIT t).2 ⟨ht, t.2⟩)
  obtain ⟨σ, hσE, hσ⟩ := exists_extension_mem_fixingSubgroup T E g hg'
  exact ⟨σ, hEsub hσE, hσ⟩

end G
end PadicSections
