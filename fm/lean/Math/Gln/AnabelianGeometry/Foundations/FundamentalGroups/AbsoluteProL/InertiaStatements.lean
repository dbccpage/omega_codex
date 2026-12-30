import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.GeometricSubgroupHomeomorph
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.MaximalProLExtensionDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement

noncomputable section

namespace PadicSections
namespace G

open B

def InertiaNontrivialDisjoint : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twBase k L A l → PadicSections.V.IsAlgebraicOverFiniteField k →
    (∀ W : towerPlace k L A l Set.univ, twStab W ≠ ⊥) ∧
    ∀ W W' : towerPlace k L A l Set.univ, W ≠ W' → twStab W ⊓ twStab W' = ⊥

def KummerCountAllPlaces : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    twBase k L A l → PadicSections.V.IsAlgebraicOverFiniteField k →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l Set.univ), IsOpen (H : Set (towerGaloisGroup₂ k L A l Set.univ)) →
      letI := layerConstantAlgebra H
      Nat.card (unramifiedHomZMod H) = Nat.card (Pic0Tors k (towerLayerField H) l)

def InertiaFrobeniusConjugation : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂],
    absHyp l ka₁ ka₂ K₁ K₂ →
    ∀ (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (c : proLGeometricGroup ka₁ K₁ l), c ≠ 1 →
      (∃ I ∈ proLInertiaGroups ka₁ K₁ l, c ∈ I) →
      ∃ (g : Gal ka₂ K₂ l) (t : ℕ), 1 ≤ t ∧ ActsAs ka₂ K₂ l g t ∧
        g * al.symm ((absThreeRes ka₁ K₁ l).symm c : Gal ka₁ K₁ l) * g⁻¹ =
          (al.symm ((absThreeRes ka₁ K₁ l).symm c : Gal ka₁ K₁ l)) ^ (Nat.card ka₂ ^ t)

end G
end PadicSections

end
