import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WithLevel.LocalRelation

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

abbrev PadicAlgClValuationResidueField (v : Valuation (PadicAlgCl l) NNReal) : Type :=
  IsLocalRing.ResidueField v.valuationSubring

def residueReduction (v : Valuation (PadicAlgCl l) NNReal) (y : PadicAlgCl l) : PadicAlgClValuationResidueField v :=
  if h : v y ≤ 1 then IsLocalRing.residue v.valuationSubring ⟨y, h⟩ else 0

def reducedPlaceCoefficient (d : AutomorphicLevelData l ka K) (x : B.HPlace ka K) : PadicAlgClValuationResidueField d.v :=
  residueReduction d.v (d.la (Finsupp.single x 1))

def reducedCharacter (d : AutomorphicLevelData l ka K) (s : K) : PadicAlgClValuationResidueField d.v :=
  if s = 0 then 0 else
    ∏ x ∈ insert d.x0 (FunctionFieldLFunctionRoots.dvF ka s).support, reducedPlaceCoefficient d x ^ (FunctionFieldLFunctionRoots.dvF ka s x)

def OrdinaryLevelHypotheses (d : AutomorphicLevelData l ka K) : Prop :=
  d.IsAdmissibleAutomorphicLevelData ∧ FunctionFieldLFunctionRoots.PhFin d.toAD ∧ FunctionFieldLFunctionRoots.WhittakerInversionFormula d.toAD ∧ FunctionFieldLFunctionRoots.CoeffIntegralOnEffectiveDivisors d.toAD ∧ FunctionFieldLFunctionRoots.A5Cong d.toAD ∧
    FunctionFieldLFunctionRoots.IteratedDifferencesOfPowersSmall d.toAD ∧ d.v (d.la (Finsupp.single d.x0 1)) = 1

def hasPolesOnlyAtBase (d : AutomorphicLevelData l ka K) (s : K) : Prop :=
  ∃ M : ℕ, s ∈ B.LSp (Finsupp.single d.x0 (M : ℤ))

def FractionOfRegularFunctions : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K]
  [Algebra ka K] (d : AutomorphicLevelData l ka K), OrdinaryLevelHypotheses d → ∀ P : Finset (B.HPlace ka K), d.x0 ∉ P →
    ∀ a : K, a ≠ 0 → (∀ V ∈ P, V.1.valuation a = 1) →
      ∃ s' : K, s' ≠ 0 ∧ hasPolesOnlyAtBase d s' ∧ hasPolesOnlyAtBase d (a * s') ∧ ∀ V ∈ P, V.1.valuation s' = 1

def ReducedCharacterKernel : Prop := MultiplicativeFiniteDegreeProd → ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K]
  [Algebra ka K] (d : AutomorphicLevelData l ka K), OrdinaryLevelHypotheses d → ∀ s s' : K, hasPolesOnlyAtBase d s → hasPolesOnlyAtBase d s' →
    (∀ x : B.HPlace ka K, x ≠ d.x0 → reducedPlaceCoefficient d x = 0 → x.1.valuation (s - s') < 1) →
      reducedCharacter d s = reducedCharacter d s'

def ReducedCharacterNeZero : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K]
  [Algebra ka K] (d : AutomorphicLevelData l ka K), OrdinaryLevelHypotheses d → ∀ s : K, s ≠ 0 → hasPolesOnlyAtBase d s →
    (∀ x : B.HPlace ka K, x ≠ d.x0 → reducedPlaceCoefficient d x = 0 → x.1.valuation s = 1) →
      reducedCharacter d s ≠ 0

def ReducedCharacterQuotient : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K]
  [Algebra ka K] (d : AutomorphicLevelData l ka K), OrdinaryLevelHypotheses d → ∀ Si : Finset (B.HPlace ka K),
    (∀ x : B.HPlace ka K, d.v (d.la (Finsupp.single x 1)) ≠ 1 → x ∈ Si) →
    ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ V ∈ Si, V.1.valuation (a - 1) < 1) → ∀ s' : K, s' ≠ 0 → hasPolesOnlyAtBase d s' →
        hasPolesOnlyAtBase d (a * s') → (∀ V ∈ Si.erase d.x0, V.1.valuation s' = 1) →
          d.v (∏ᶠ x : B.HPlace ka K, d.la (Finsupp.single x 1) ^ (D x)) ≤ 1 ∧
          residueReduction d.v (∏ᶠ x : B.HPlace ka K, d.la (Finsupp.single x 1) ^ (D x)) *
            reducedCharacter d s' = reducedCharacter d (a * s')

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
