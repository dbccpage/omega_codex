import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.RelationUniqueness

open Filter Complex
open scoped Classical

namespace GeneralLinearForms.Proofs₂.CayleyRelationProperties

theorem main : GeneralLinearForms.CayleyRelation.CayleyRelationMul → GeneralLinearForms.CayleyRelation.RelationFiniteProducts := by
  intro hM ι _ H H' m h
  have key : ∀ t : Finset ι, GeneralLinearForms.CayleyRelation.CayleyShiftRelation (fun s => ∏ i ∈ t, H i s) (fun s => ∏ i ∈ t, H' i s)
      (∑ i ∈ t, m i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1, fun _ => 1, 1, 0, differentiable_const _, differentiable_const _,
        one_ne_zero, ⟨0, one_ne_zero⟩, ?_, ?_⟩ <;> intro s _ <;> simp
    | insert a t ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      exact hM _ _ _ _ _ _ (h a) ih
  exact key Finset.univ

end GeneralLinearForms.Proofs₂.CayleyRelationProperties
