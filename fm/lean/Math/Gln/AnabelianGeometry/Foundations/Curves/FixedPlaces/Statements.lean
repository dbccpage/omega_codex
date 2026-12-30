import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.DescentStatement

namespace PadicSections
namespace G

def IsFixedPlace (Si N : Type) [Group Si] [Field N] [MulSemiringAction Si N] (k1 : Subfield N)
    (V : B.HPlace k1 N) : Prop :=
  ∀ (s : Si) (x : N), x ∈ V.1 ↔ s • x ∈ V.1

def placeOrbit (Si N : Type) [Group Si] [Field N] [MulSemiringAction Si N] (k1 : Subfield N)
    (V : B.HPlace k1 N) : Set (B.HPlace k1 N) :=
  {W | ∃ s : Si, ∀ x : N, x ∈ W.1 ↔ s⁻¹ • x ∈ V.1}

def IsFixedPlaceData (Si N : Type) [Group Si] [Field N] [MulSemiringAction Si N] (k1 : Subfield N) (l : ℕ) : Prop :=
  l.Prime ∧ IsAlgClosed k1 ∧ IsFieldDescentData Si N k1 ∧ B.IsFunField k1 N ∧ Set.Infinite {x : N | x ∈ k1 ∧ ∀ s : Si, s • x = x} ∧
  ∀ (Y : Finset N), (↑Y : Set N) ⊆ k1 → ∀ H : Subgroup Si,
    (∀ s : Si, (∀ y ∈ Y, s • y = y) → s ∈ H) → ∃ e : ℕ, H.index = l ^ e

def InfinitelyManyFixedPlaces : Prop := ∀ (Si N : Type) [Group Si] [Field N] [MulSemiringAction Si N] (k1 : Subfield N) (l : ℕ),
  IsFixedPlaceData Si N k1 l → (∃ y0 : B.HPlace k1 N, IsFixedPlace Si N k1 y0) →
  Set.Infinite {V : B.HPlace k1 N | IsFixedPlace Si N k1 V}

def ExistsFixedFunctionCoprimeDegree : Prop := ∀ (Si N : Type) [Group Si] [Field N] [MulSemiringAction Si N] (k1 : Subfield N) (l : ℕ),
  IsFixedPlaceData Si N k1 l → ∀ c : B.HPlace k1 N, IsFixedPlace Si N k1 c →
  ∃ (f1 : N) (x' : B.HPlace k1 N), (∀ s : Si, s • f1 = f1) ∧ Transcendental k1 f1 ∧
    ¬ l ∣ Module.finrank (IntermediateField.adjoin k1 {f1}) N ∧
    (∀ V : B.HPlace k1 N, V.1.valuation f1 ≠ 1 → IsFixedPlace Si N k1 V ∧ V ≠ c) ∧
    c.1.valuation f1 = 1 ∧ IsFixedPlace Si N k1 x' ∧ x' ≠ c ∧ x'.1.valuation (f1 - 1) < 1

end G
end PadicSections
