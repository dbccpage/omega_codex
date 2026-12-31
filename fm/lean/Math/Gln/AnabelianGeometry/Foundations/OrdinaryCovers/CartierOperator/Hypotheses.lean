import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

def SeparableOfCoprimeDegree (q : ℕ) : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [Algebra F E] [CharP F q], q.Prime → ∀ l : ℕ, 0 < l →
    l.Coprime q → Module.finrank F E = l → Algebra.IsSeparable F E

def FormPullbackInjSeparable : Prop :=
  ∀ (k F E : Type u) [Field k] [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E], FiniteDimensional F E → Algebra.IsSeparable F E →
      Function.Injective (pull (k := k) (F := F) E)

def FiniteOverTranscendental₂ (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F →
    ∀ a : F, Transcendental k a → FiniteDimensional (IntermediateField.adjoin k {a}) F

def FrobeniusRankLe (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F →
    ∀ b : Fin (q + 1) → F, ∃ c : Fin (q + 1) → F, c ≠ 0 ∧ ∑ i, c i ^ q * b i = 0

def FrobeniusNonPowerPowersIndep (q : ℕ) : Prop :=
  ∀ (F : Type u) [Field F] [CharP F q], q.Prime → ∀ t : F, (∀ g : F, g ^ q ≠ t) →
    ∀ g : Fin q → F, ∑ j : Fin q, g j ^ q * t ^ (j : ℕ) = 0 → g = 0

def UniformizerNotQthPower (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [Field F] [Algebra k F], 2 ≤ q → ∀ (V : HPlace k F) (t : F),
    IsUnif V t → ∀ g : F, g ^ q ≠ t

def PlaceHasTranscendental (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F →
    ∀ V : HPlace k F, ∃ a : F, a ≠ 0 ∧ V.1.valuation a < 1 ∧ Transcendental k a

def ValueCosetsBound (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F →
    ∀ (V : HPlace k F) (a : F), a ≠ 0 → V.1.valuation a < 1 →
      FiniteDimensional (IntermediateField.adjoin k {a}) F → ∀ (m : ℕ) (y : Fin m → F),
      (∀ i, y i ≠ 0) → (∀ i j, i ≠ j → ∀ n : ℤ, V.1.valuation (y i) ≠ V.1.valuation (y j) * V.1.valuation a ^ n) →
      m ≤ Module.finrank (IntermediateField.adjoin k {a}) F

def DiscreteOfCosetBound (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F →
    ∀ (V : HPlace k F) (a : F) (N : ℕ), a ≠ 0 → V.1.valuation a < 1 →
      (∀ (m : ℕ) (y : Fin m → F), (∀ i, y i ≠ 0) →
        (∀ i j, i ≠ j → ∀ n : ℤ, V.1.valuation (y i) ≠ V.1.valuation (y j) * V.1.valuation a ^ n) → m ≤ N) →
      ∃ t : F, IsUnif V t ∧ ∀ h : F, h ≠ 0 → ∃ n : ℤ, V.1.valuation h = V.1.valuation t ^ n

def PlacesDiscrete₂ (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F →
    ∀ V : HPlace k F, ∃ t : F, IsUnif V t ∧ ∀ h : F, h ≠ 0 → ∃ n : ℤ, V.1.valuation h = V.1.valuation t ^ n

def PlacesWeakApproximation (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F →
    ∀ (m : ℕ) (V : Fin m → HPlace k F), Function.Injective V → ∀ i, ∃ u : F,
      (V i).1.valuation (u - 1) < 1 ∧ ∀ j, j ≠ i → (V j).1.valuation u < 1

def ZeroCountLeExtensionDegree (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F →
    ∀ f : F, (∀ c : k, f ≠ algebraMap k F c) → FiniteDimensional (IntermediateField.adjoin k {f}) F →
      ∀ (m : ℕ) (V : Fin m → HPlace k F), Function.Injective V → (∀ i, (V i).1.valuation f < 1) →
        m ≤ Module.finrank (IntermediateField.adjoin k {f}) F

def FormPullbackInjCoprimeDegImplication (q : ℕ) : Prop :=
  SeparableOfCoprimeDegree.{u} q → FormPullbackInjSeparable.{u} → FormPullbackInjCoprimeDeg.{u} q

def FrobeniusRankLeImplication (q : ℕ) : Prop :=
  FiniteOverTranscendental₂.{u} q → FrobeniusRankLe.{u} q

def FrobeniusUniformizerPowersSpanImplication (q : ℕ) : Prop :=
  FrobeniusRankLe.{u} q → FrobeniusNonPowerPowersIndep.{u} q → UniformizerNotQthPower.{u} q → FrobeniusUniformizerPowersSpan.{u} q

def PlacesDiscreteImplication (q : ℕ) : Prop :=
  PlaceHasTranscendental.{u} q → FiniteOverTranscendental₂.{u} q → ValueCosetsBound.{u} q → DiscreteOfCosetBound.{u} q → PlacesDiscrete₂.{u} q

def ValueZPowUniformizerImplication (q : ℕ) : Prop :=
  PlacesDiscrete₂.{u} q → ValueZPowUniformizer.{u} q

def OCaInPlaceLOf (q : ℕ) : Prop :=
  PlacesDiscrete₂.{u} q → OCaInPlace.{u} q

def PlacesWeakApproximationImplication (q : ℕ) : Prop :=
  PlacesDiscrete₂.{u} q → PlacesWeakApproximation.{u} q

def ZeroCountLeDegreeImplication (q : ℕ) : Prop :=
  PlacesWeakApproximation.{u} q → ZeroCountLeExtensionDegree.{u} q

def ExistsPrincipalDivisorImplication (q : ℕ) : Prop :=
  ZeroCountLeExtensionDegree.{u} q → FiniteOverTranscendental₂.{u} q → PlacesDiscrete₂.{u} q → ExistsPrincipalDivisor.{u} q

def SeparableOfCoprimeDegreeUnconditional (q : ℕ) : Prop :=
  SeparableOfCoprimeDegree.{u} q

def FormPullbackInjSeparableUnconditional (q : ℕ) : Prop :=
  FormPullbackInjSeparable.{u}

def FiniteOverTranscendentalUnconditional (q : ℕ) : Prop :=
  FiniteOverTranscendental₂.{u} q

def FrobeniusNonPowerPowersIndepUnconditional (q : ℕ) : Prop :=
  FrobeniusNonPowerPowersIndep.{u} q

def UniformizerNotQthPowerUnconditional (q : ℕ) : Prop :=
  UniformizerNotQthPower.{u} q

def PlaceHasTranscendentalUnconditional (q : ℕ) : Prop :=
  PlaceHasTranscendental.{u} q

def ValueCosetsBoundUnconditional (q : ℕ) : Prop :=
  ValueCosetsBound.{u} q

def DiscreteOfCosetBoundUnconditional (q : ℕ) : Prop :=
  DiscreteOfCosetBound.{u} q

end Z
end PadicSections
