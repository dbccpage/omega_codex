import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.OpenNormalCore
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.LayerFunctionField

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def ptTwBigB_M {S : Set (HPlace k L)} (R : Subgroup (towerGaloisGroup₂ k L A l S)) (y : twT k L A l S) :
    IntermediateField L (twT k L A l S) :=
  IntermediateField.fixedField R ⊔ IntermediateField.adjoin L {y}

def ptTwBigB_H {S : Set (HPlace k L)} (R : Subgroup (towerGaloisGroup₂ k L A l S)) (y : twT k L A l S) :
    Subgroup (towerGaloisGroup₂ k L A l S) :=
  (ptTwBigB_M R y).fixingSubgroup

theorem ptTwBigB_fd {S : Set (HPlace k L)} (R : Subgroup (towerGaloisGroup₂ k L A l S))
    (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) (y : twT k L A l S) :
    FiniteDimensional L (ptTwBigB_M R y) := by
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  have := towerLayerField_finiteDimensional R hR
  have hy : IsIntegral L y := Algebra.IsSeparable.isIntegral L y
  have : FiniteDimensional L (IntermediateField.adjoin L {y}) :=
    IntermediateField.adjoin.finiteDimensional hy
  unfold ptTwBigB_M
  infer_instance

theorem ptTwBigB_open {S : Set (HPlace k L)} (R : Subgroup (towerGaloisGroup₂ k L A l S))
    (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) (y : twT k L A l S) :
    IsOpen (ptTwBigB_H R y : Set (towerGaloisGroup₂ k L A l S)) := by
  have := ptTwBigB_fd R hR y
  exact IntermediateField.fixingSubgroup_isOpen _

theorem ptTwBigB_fix {S : Set (HPlace k L)} (R : Subgroup (towerGaloisGroup₂ k L A l S))
    (y : twT k L A l S) :
    IntermediateField.fixedField (ptTwBigB_H R y) = ptTwBigB_M R y := by
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  exact InfiniteGalois.fixedField_fixingSubgroup (ptTwBigB_M R y)

theorem ptTwBigB_le {S : Set (HPlace k L)} (R : Subgroup (towerGaloisGroup₂ k L A l S))
    (hR : IsOpen (R : Set (towerGaloisGroup₂ k L A l S))) (y : twT k L A l S) : ptTwBigB_H R y ≤ R := by
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  have hc : IsClosed (R : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isClosed_of_isOpen R hR
  have e := InfiniteGalois.fixingSubgroup_fixedField ⟨R, hc⟩
  intro σ hσ
  have h1 : σ ∈ (IntermediateField.fixedField R).fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone le_sup_left hσ
  rw [e] at h1
  exact h1

theorem self_mem_simpleLayer {S : Set (HPlace k L)} (R : Subgroup (towerGaloisGroup₂ k L A l S)) (y : twT k L A l S) :
    y ∈ ptTwBigB_M R y :=
  le_sup_right (a := IntermediateField.fixedField R) (IntermediateField.subset_adjoin L {y} rfl)

end G
end PadicSections

end
