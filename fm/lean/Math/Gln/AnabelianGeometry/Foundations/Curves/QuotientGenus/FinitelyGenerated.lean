import Mathlib

namespace PadicSections
namespace G

theorem intermediateField_fg_of_isAlgebraic_adjoin {k F : Type} [Field k] [Field F] [Algebra k F] (K : IntermediateField k F)
    (hF : (⊤ : IntermediateField k F).FG) (z : F) (hzK : z ∈ K)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k {z}) F) :
    (⊤ : IntermediateField k K).FG := by
  set L := IntermediateField.adjoin k {z} with hLdef
  have hL : L ≤ K := IntermediateField.adjoin_simple_le_iff.mpr hzK
  have : Algebra.EssFiniteType k F := IntermediateField.fg_top_iff.mp hF
  have : Algebra.EssFiniteType L F := .of_comp k L F
  obtain ⟨t, ht⟩ := IntermediateField.fg_top_iff.mpr (inferInstance : Algebra.EssFiniteType L F)
  have h1 : FiniteDimensional L (IntermediateField.adjoin L (t : Set F)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
  rw [ht] at h1
  have : FiniteDimensional L F :=
    LinearEquiv.finiteDimensional (IntermediateField.topEquiv (F := L) (E := F)).toLinearEquiv
  obtain ⟨T, hT⟩ := IntermediateField.fg_of_noetherian (IntermediateField.extendScalars hL)
  have hK : K = IntermediateField.adjoin k ({z} ∪ (T : Set F)) := by
    rw [← IntermediateField.adjoin_adjoin_left, ← hLdef, hT]
    rfl
  have hKfg : K.FG := IntermediateField.fg_def.mpr ⟨_, (Set.finite_singleton z).union T.finite_toSet, hK.symm⟩
  exact IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr hKfg)

end G
end PadicSections
