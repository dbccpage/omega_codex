import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.RelationUniqueness

open Filter Complex
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyRelationKeyLemma
open GeneralLinearForms.CayleyRelation

theorem main : CayleyRelationCongrFarRight → RelationFiniteProducts → St_key1 → St_key := by
  intro hrelC hrelPr hkey1 ι ι' _ _ H H' m J J' m' σ₁ hR hR' hp
  have A := hrelPr ι H H' m hR
  have B := hrelPr ι' J J' m' hR'
  have B' := hrelC (fun s => ∏ j, J j s) (fun s => ∏ j, J' j s) (fun s => ∏ i, H i s) (fun s => ∏ i, H' i s) (∑ j, m' j) σ₁ (fun s hs => ⟨(hp s hs).1.symm, (hp s hs).2.1.symm⟩) B
  exact hkey1 _ _ _ _ σ₁ (fun s hs => ⟨(hp s hs).2.2.1, (hp s hs).2.2.2⟩) A B'

end GeneralLinearForms.Proofs₂.CayleyRelationKeyLemma
