import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

abbrev maximalProLExtension (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) :
    IntermediateField L A :=
  twT k L A l Set.univ

abbrev fullTowerGaloisGroup (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) :
    Type :=
  towerGaloisGroup₂ k L A l Set.univ

abbrev fullTowerPlace (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) :
    Type :=
  towerPlace k L A l Set.univ

def fullTowerLayerConstants {l : ℕ} (E : IntermediateField L (maximalProLExtension k L A l)) : Subfield E :=
  ((algebraMap L E).comp (algebraMap k L)).fieldRange

def fullTowerInertiaGroups (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) :
    Set (Subgroup (fullTowerGaloisGroup k L A l)) :=
  {I | ∃ W : fullTowerPlace k L A l, I = twStab W}

def fullTowerLayerPicardTorsion (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) : Prop :=
  ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    PicHyp (fullTowerLayerConstants (IntermediateField.fixedField H)) (IntermediateField.fixedField H) ∧
    ∀ g : ℤ, IsGenus (fullTowerLayerConstants (IntermediateField.fixedField H)) (IntermediateField.fixedField H) g →
      Nat.card (Pic0Tors (fullTowerLayerConstants (IntermediateField.fixedField H))
        (IntermediateField.fixedField H) l) = l ^ (2 * g.toNat)

variable {k' L' A' : Type} [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']

def fullTowerPreservesInertia {l : ℕ} (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) : Prop :=
  ∀ I : Subgroup (fullTowerGaloisGroup k L A l), I ∈ fullTowerInertiaGroups k L A l ↔ I.map al.toMonoidHom ∈ fullTowerInertiaGroups k' L' A' l

def fullTowerPreservesGenusTorsion (p : ℕ) {l : ℕ} (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) : Prop :=
  ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    (∀ g : ℤ, IsGenus (fullTowerLayerConstants (IntermediateField.fixedField H)) (IntermediateField.fixedField H) g ↔
      IsGenus (fullTowerLayerConstants (IntermediateField.fixedField (H.map al.toMonoidHom)))
        (IntermediateField.fixedField (H.map al.toMonoidHom)) g) ∧
    Nat.card (Pic0Tors (fullTowerLayerConstants (IntermediateField.fixedField H))
        (IntermediateField.fixedField H) p) =
      Nat.card (Pic0Tors (fullTowerLayerConstants (IntermediateField.fixedField (H.map al.toMonoidHom)))
        (IntermediateField.fixedField (H.map al.toMonoidHom)) p) ∧
    Nat.card (Pic0Tors (fullTowerLayerConstants (IntermediateField.fixedField H))
        (IntermediateField.fixedField H) l) =
      Nat.card (Pic0Tors (fullTowerLayerConstants (IntermediateField.fixedField (H.map al.toMonoidHom)))
        (IntermediateField.fixedField (H.map al.toMonoidHom)) l)

def fullTowerHypotheses (p l : ℕ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] :
    Prop :=
  IsAlgClosed k ∧ CharP k p ∧ IsFunField k L ∧ IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧
    fullTowerLayerPicardTorsion k L A l

end G
end PadicSections

end
