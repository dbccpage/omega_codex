import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem exists_normal_isOpen_le_tower (hB : twBase k L A l) (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    ∃ N : Subgroup (towerGaloisGroup₂ k L A l S), N.Normal ∧ IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) ∧ N ≤ H := by
  obtain ⟨-, hc, htd, -⟩ := galois_towerGroup_isProL k L A l S hB
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hH H.one_mem
  exact ⟨N.toSubgroup, N.isNormal', N.isOpen', hN⟩

theorem mem_iff_fix_fixedField_of_isOpen_tower (N : Subgroup (towerGaloisGroup₂ k L A l S)) (hN : IsOpen (N : Set (towerGaloisGroup₂ k L A l S)))
    (g : towerGaloisGroup₂ k L A l S) :
    g ∈ N ↔ ∀ x ∈ IntermediateField.fixedField N, g x = x := by
  have := isGalois_proLTower k L A l S
  have hc : IsClosed (N : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isClosed_of_isOpen N hN
  have h := InfiniteGalois.fixingSubgroup_fixedField ⟨N, hc⟩
  have e : g ∈ N ↔ g ∈ (IntermediateField.fixedField N).fixingSubgroup := by
    rw [show (IntermediateField.fixedField N).fixingSubgroup = N from h]
  rw [e, IntermediateField.mem_fixingSubgroup_iff]

theorem isGalois_fixedField_of_isOpen_tower (N : Subgroup (towerGaloisGroup₂ k L A l S)) [N.Normal]
    (hN : IsOpen (N : Set (towerGaloisGroup₂ k L A l S))) :
    IsGalois L (IntermediateField.fixedField N) := by
  have := isGalois_proLTower k L A l S
  have hc : IsClosed (N : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isClosed_of_isOpen N hN
  have h := InfiniteGalois.fixingSubgroup_fixedField ⟨N, hc⟩
  apply (InfiniteGalois.normal_iff_isGalois (IntermediateField.fixedField N)).1
  rw [show (IntermediateField.fixedField N).fixingSubgroup = N from h]
  infer_instance

theorem card_aut_fixedField_eq_index_tower (N : Subgroup (towerGaloisGroup₂ k L A l S)) [N.Normal]
    (hN : IsOpen (N : Set (towerGaloisGroup₂ k L A l S))) :
    Nat.card (IntermediateField.fixedField N ≃ₐ[L] IntermediateField.fixedField N) = N.index := by
  have := isGalois_proLTower k L A l S
  have hc : IsClosed (N : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isClosed_of_isOpen N hN
  have : (ClosedSubgroup.toSubgroup ⟨N, hc⟩).Normal := by assumption
  rw [Subgroup.index]
  exact (Nat.card_congr (InfiniteGalois.normalAutEquivQuotient ⟨N, hc⟩).toEquiv).symm

end G
end PadicSections

end
