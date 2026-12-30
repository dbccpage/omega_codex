import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.FiniteExtensionFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem finiteDimensional_openLayer (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    FiniteDimensional L (towerLayerField H) := by
  have := isGalois_proLTower k L A l S
  have hc : IsClosed (H : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isClosed_of_isOpen H hH
  have h := InfiniteGalois.fixingSubgroup_fixedField ⟨H, hc⟩
  apply (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField H)).mp
  have : (IntermediateField.fixedField H).fixingSubgroup = H := h
  have e : (IntermediateField.fixedField H).fixingSubgroup.carrier = (H : Set (towerGaloisGroup₂ k L A l S)) := by
    rw [this]; rfl
  rw [e]
  exact hH

theorem isFunField_openLayer (hk : IsAlgClosed k) (hL : IsFunField k L) (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra H
    IsFunField k (towerLayerField H) := by
  letI := layerConstantAlgebra H
  have : IsScalarTower k L (towerLayerField H) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := finiteDimensional_openLayer H hH
  exact isFunField_of_finiteDimensional₃ hL

theorem exists_isPrimitiveRoot_of_isAlgClosed (hk : IsAlgClosed k) {n : ℕ} (hn : (n : k) ≠ 0) :
    ∃ ζ : k, IsPrimitiveRoot ζ n := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn Nat.cast_zero
  have : NeZero n := ⟨hn0⟩
  have : NeZero (n : k) := ⟨hn⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic n k)
    (degree_cyclotomic_pos n k (Nat.pos_of_ne_zero hn0)).ne.symm
  exact ⟨ζ, (isRoot_cyclotomic_iff).mp hζ⟩

end G
end PadicSections

end
