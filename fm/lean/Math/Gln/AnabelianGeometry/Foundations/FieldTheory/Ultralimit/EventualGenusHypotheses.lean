import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.Statement

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable (U : Ultrafilter ℕ) {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

def EventualGenusHypotheses (g : ℤ) : Prop :=
  (∀ i, IsAlgClosed (k i) ∧ B.IsFunField (k i) (L i)) ∧
    ∀ᶠ i in (U : Filter ℕ), B.IsGenus (k i) (L i) g

def UltralimitFunFieldAE (g : ℤ) : Prop :=
  EventualGenusHypotheses (k := k) (L := L) U g → ∃ (S : IntermediateField (UP U k) (UP U L))
    (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S),
    (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U ∧ A2 S g ∧ A3 S pl ∧ A4 S pl ∧
    (∀ N : ℕ, 1 ≤ N →
      ((∀ x : B.PicardZero (UP U k) S, ∃ y, N • y = x) ↔
        ∀ᶠ i in (U : Filter ℕ), ∀ x : B.PicardZero (k i) (L i), ∃ y, N • y = x) ∧
      ∀ c : ℕ, (∀ᶠ i in (U : Filter ℕ), Nat.card (B.Pic0Tors (k i) (L i) N) = c) →
        Nat.card (B.Pic0Tors (UP U k) S N) = c) ∧
    ((∀ᶠ i in (U : Filter ℕ), V.IsAlgebraicOverFiniteField (k i)) → PicHyp (UP U k) S)

end UltralimitFunctionField
end G
end PadicSections
