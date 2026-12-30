import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

def twMatchNC {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
    (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S') : Prop :=
  IsAlgClosed k ∧ IsAlgClosed k' ∧ IsFunField k L ∧ IsFunField k' L' ∧
  IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧ IsAlgClosed A' ∧ Algebra.IsAlgebraic L' A' ∧
  (l : k) ≠ 0 ∧ (l : k') ≠ 0 ∧ l.Prime ∧
  twHypS S ∧ twHypS S' ∧ PadicSections.V.IsAlgebraicOverFiniteField k ∧ PadicSections.V.IsAlgebraicOverFiniteField k' ∧
  twFrob Q ph ∧ twFrob Q ps ∧
  ∀ g g', twIsConj ph g g' → twIsConj ps (al g) (al g')

def MatchPreservesCuspInertia : Prop :=
  ∀ (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ)
    (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), twMatchNC S S' Q ph ps al →
    ∀ I : Subgroup (towerGaloisGroup₂ k L A l S),
      I ∈ towerInertiaGroupsOverSet l S ↔ I.map al.toMulEquiv.toMonoidHom ∈ towerInertiaGroupsOverSet l S'

end G
end PadicSections

end
