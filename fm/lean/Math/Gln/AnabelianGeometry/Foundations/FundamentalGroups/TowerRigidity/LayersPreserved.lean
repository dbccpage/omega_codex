import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections.G

open B

theorem genRigKeep : RigidityAutPreservesLayers := by
  intro k L A _ _ _ _ _ hk hA halg hF p l hp hc hl hlp hPic S hS σ h1 h2 h3 h4 N hN a
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  set N' : IntermediateField L (twT k L A l S) := IntermediateField.comap (twT k L A l S).val N
  have hmem : ∀ x : twT k L A l S, (x : A) ∈ N ↔ x ∈ N' := fun x => Iff.rfl
  have hfix := InfiniteGalois.fixedField_fixingSubgroup N'
  have key : ∀ x : twT k L A l S, x ∈ N' ↔
      ∀ δ : towerGaloisGroup₂ k L A l S, (∀ y ∈ N', δ y = y) → δ x = x := by
    intro x
    constructor
    · intro hx δ hδ; exact hδ x hx
    · intro H
      rw [← hfix]
      intro δ
      exact H δ.1 ((IntermediateField.mem_fixingSubgroup_iff _ _).1 δ.2)
  rw [hmem, hmem, key, key]
  constructor
  · intro H δ hδ
    rw [← h4, H δ hδ]
  · intro H δ hδ
    apply σ.injective
    rw [h4, H δ hδ]

end PadicSections.G
