import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.EventualGenusHypotheses

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable (U : Ultrafilter ℕ) {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

def AeA4 (g : ℤ) : Prop :=
  EventualGenusHypotheses (k := k) (L := L) U g → ∀ S : IntermediateField (UP U k) (UP U L),
    (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U → ∀ pl, A3 S pl → A4 S pl

def EventualGenusLimitFunctionField (g : ℤ) : Prop :=
  EventualGenusHypotheses (k := k) (L := L) U g → ∀ S : IntermediateField (UP U k) (UP U L),
    (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U → ∀ pl, A3 S pl → A4 S pl → A2 S g

def AeU5 (g : ℤ) : Prop :=
  EventualGenusHypotheses (k := k) (L := L) U g → ∀ (S : IntermediateField (UP U k) (UP U L))
    (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S),
    (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U → A3 S pl → A4 S pl →
    ∀ N : ℕ, 1 ≤ N →
      ((∀ x : B.PicardZero (UP U k) S, ∃ y, N • y = x) ↔
        ∀ᶠ i in (U : Filter ℕ), ∀ x : B.PicardZero (k i) (L i), ∃ y, N • y = x) ∧
      ∀ c : ℕ, (∀ᶠ i in (U : Filter ℕ), Nat.card (B.Pic0Tors (k i) (L i) N) = c) →
        Nat.card (B.Pic0Tors (UP U k) S N) = c

def EventualGenusPlaceStatement (g : ℤ) : Prop :=
  EventualGenusHypotheses (k := k) (L := L) U g → ∀ (S : IntermediateField (UP U k) (UP U L))
    (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S),
    (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U → A3 S pl → A4 S pl →
    (∀ᶠ i in (U : Filter ℕ), V.IsAlgebraicOverFiniteField (k i)) → PicHyp (UP U k) S

end UltralimitFunctionField
end G
end PadicSections
