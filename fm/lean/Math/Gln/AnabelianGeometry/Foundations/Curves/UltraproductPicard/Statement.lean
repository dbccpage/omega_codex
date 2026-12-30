import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

def U5 (g : ℤ) (S : IntermediateField (UP U k) (UP U L))
    (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S) : Prop :=
  Std (k := k) (L := L) g → (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U → A3 S pl →
  ∀ N : ℕ, 1 ≤ N →
    ((∀ x : B.PicardZero (UP U k) S, ∃ y, N • y = x) ↔
      ∀ᶠ i in (U : Filter ℕ), ∀ x : B.PicardZero (k i) (L i), ∃ y, N • y = x) ∧
    ∀ c : ℕ, (∀ᶠ i in (U : Filter ℕ), Nat.card (B.Pic0Tors (k i) (L i) N) = c) →
      Nat.card (B.Pic0Tors (UP U k) S N) = c

def U5b (g : ℤ) : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → V.IsAlgebraicOverFiniteField K → B.IsFunField K F →
    B.IsGenus K F g → ∀ N : ℕ, 1 ≤ N →
      Finite (B.Pic0Tors K F N) ∧ Nat.card (B.Pic0Tors K F N) ≤ N ^ (2 * g.toNat)

def U5h (g : ℤ) (S : IntermediateField (UP U k) (UP U L))
    (pl : (∀ i, B.HPlace (k i) (L i)) → B.HPlace (UP U k) S) : Prop :=
  Std (k := k) (L := L) g → (∀ i, V.IsAlgebraicOverFiniteField (k i)) → (S : Set (UP U L)) = BoundedDegreeClasses (k := k) U → A3 S pl →
    PicHyp (UP U k) S

end UltralimitFunctionField
end G
end PadicSections
