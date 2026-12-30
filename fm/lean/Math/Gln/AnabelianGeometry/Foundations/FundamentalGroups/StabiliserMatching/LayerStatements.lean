import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.BackAndForthGluing.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Statement

noncomputable section

namespace PadicSections
namespace G
namespace LayerGenusAndTorsion

open B CurveSequenceStatements

def LayerIsFunctionField₂ : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ),
    IsAlgClosed k → IsFunField k L → IsAlgClosed A → Algebra.IsAlgebraic L A →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
      IsFunField (fullTowerLayerConstants (IntermediateField.fixedField H)) (IntermediateField.fixedField H) ∧
      ∃ g : ℤ, 0 ≤ g ∧
        IsGenus (fullTowerLayerConstants (IntermediateField.fixedField H)) (IntermediateField.fixedField H) g

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

def TorsKeep : Prop :=
  ∀ (c c' : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (z' : ℕ → HPlace c'.k c'.L)
    (al : fullTowerGaloisGroup c.k c.L c.A l ≃ₜ* fullTowerGaloisGroup c'.k c'.L c'.A l),
    NewSeq c z → Covers c z → NewSeq c' z' → Covers c' z' → Cmp c c' z z' al → l ≠ p →
    fullTowerPreservesInertia al →
    ∀ H : Subgroup (fullTowerGaloisGroup c.k c.L c.A l), IsOpen (H : Set (fullTowerGaloisGroup c.k c.L c.A l)) →
      Nat.card (Pic0Tors (fullTowerLayerConstants (IntermediateField.fixedField H))
          (IntermediateField.fixedField H) p) =
        Nat.card (Pic0Tors (fullTowerLayerConstants (IntermediateField.fixedField (H.map al.toMonoidHom)))
          (IntermediateField.fixedField (H.map al.toMonoidHom)) p) ∧
      Nat.card (Pic0Tors (fullTowerLayerConstants (IntermediateField.fixedField H))
          (IntermediateField.fixedField H) l) =
        Nat.card (Pic0Tors (fullTowerLayerConstants (IntermediateField.fixedField (H.map al.toMonoidHom)))
          (IntermediateField.fixedField (H.map al.toMonoidHom)) l)

end LayerGenusAndTorsion
end G
end PadicSections

end
