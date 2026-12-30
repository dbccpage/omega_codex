import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

noncomputable section

namespace PadicSections
namespace G
namespace FrattiniQuotientBounds

open B FrattiniFrame

def BdHyp (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (p g l t : ℕ)
    (T : Set (HPlace k L)) : Prop :=
  IsAlgClosed k ∧ CharP k p ∧ p.Prime ∧ PadicSections.V.IsAlgebraicOverFiniteField k ∧ l.Prime ∧ (l : k) ≠ 0 ∧
    IsFunField k L ∧ IsGenus k L (g : ℤ) ∧ IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧
    T.Finite ∧ T.ncard ≤ t

def FrattiniQuotientOrderBound : Prop :=
  ∀ p g l t j : ℕ, ∃ N : ℕ, ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] (T : Set (HPlace k L)), BdHyp k L A p g l t T →
      Nat.card (towerGaloisGroup₂ k L A l T ⧸ frattiniSeries₂ (towerGaloisGroup₂ k L A l T) l j) ≤ N

def PicardTorsionOrderBound : Prop :=
  ∀ p g l t j : ℕ, ∃ R : ℕ, ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] (T : Set (HPlace k L)), BdHyp k L A p g l t T →
      ∀ H : Subgroup (towerGaloisGroup₂ k L A l T), frattiniSeries₂ (towerGaloisGroup₂ k L A l T) l j ≤ H →
        letI : Algebra k (IntermediateField.fixedField H) :=
          ((algebraMap L (IntermediateField.fixedField H)).comp (algebraMap k L)).toAlgebra
        Nat.card (Pic0Tors k (IntermediateField.fixedField H) (ringChar k)) ≤ R

end FrattiniQuotientBounds
end G
end PadicSections
