import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement

noncomputable section

namespace PadicSections.G

open B

def TowerCentraliserRigidity : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    IsAlgClosed k → IsAlgClosed A → Algebra.IsAlgebraic L A → B.IsFunField k L →
  ∀ (p l : ℕ), p.Prime → CharP k p → l.Prime → l ≠ p → UltralimitFunctionField.PicAll →
  ∀ (S : Set (HPlace k L)), twHypS (k := k) (L := L) S →
  ∀ σ : twT k L A l S ≃+* twT k L A l S,
    (∀ c : k, σ (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c)) →
    (∀ x : L, ∃ y : L, σ (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : L, ∃ y : L, σ.symm (algebraMap L _ x) = algebraMap L _ y) →
    (∀ (δ : towerGaloisGroup₂ k L A l S) (a : twT k L A l S), σ (δ a) = δ (σ a)) →
    ∀ a, σ a = a

end PadicSections.G
