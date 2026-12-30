import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.ResidueCover
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.Defs

noncomputable section

namespace PadicSections
namespace G

open B

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} (W : ValuationSubring (twT k₁ L A l (Set.range S)))
  [Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))]
  (N : IntermediateField L (twT k₁ L A l (Set.range S)))

theorem mem_layerResidueField_iff
    (hA : ∀ z, algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) z
      = algebraMap (IsLocalRing.ResidueField W) _ (grdOneLM W z))
    (y : AlgebraicClosure (IsLocalRing.ResidueField W)) :
    y ∈ layerResidueField W N ↔
      ∃ d ∈ layerResidueSet W N, algebraMap (IsLocalRing.ResidueField W) _ d = y := by
  constructor
  · intro hy
    let F : IntermediateField (IsLocalRing.ResidueField (towerRingComapBase W))
        (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
      { carrier := algebraMap (IsLocalRing.ResidueField W) _ '' layerResidueSet W N
        mul_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x * y, layerResidueSet_mul W N hx hy, map_mul _ _ _⟩
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x + y, layerResidueSet_add W N hx hy, map_add _ _ _⟩
        algebraMap_mem' := fun z => ⟨grdOneLM W z, layerResidueSet_LM W N z, (hA z).symm⟩
        inv_mem' := by
          rintro _ ⟨x, hx, rfl⟩
          exact ⟨x⁻¹, layerResidueSet_inv W N hx, map_inv₀ _ _⟩ }
    have hle : layerResidueField W N ≤ F := by
      unfold layerResidueField
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨IsLocalRing.residue W a, ⟨a, ha, rfl⟩, rfl⟩
    exact hle hy
  · rintro ⟨d, ⟨a, ha, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩

end G
end PadicSections
