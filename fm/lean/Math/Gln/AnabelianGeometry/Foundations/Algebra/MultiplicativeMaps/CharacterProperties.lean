import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.MultiplicativeMaps.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

def ReducedCharacterMul : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K]
  [Algebra ka K] (d : AutomorphicLevelData l ka K), OrdinaryLevelHypotheses d → ∀ s t : K, hasPolesOnlyAtBase d s → hasPolesOnlyAtBase d t →
    reducedCharacter d (s * t) = reducedCharacter d s * reducedCharacter d t

def ReducedCharacterDifferences : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K]
  [Algebra ka K] (d : AutomorphicLevelData l ka K), OrdinaryLevelHypotheses d → ∃ Bd : ℕ, ∀ M : ℕ, 2 * d.g - 2 < (M : ℤ) →
    ∀ (h : Fin (Bd + 1) → K) (x : K), (∀ i, h i ∈ B.LSp (Finsupp.single d.x0 (M : ℤ))) →
      x ∈ B.LSp (Finsupp.single d.x0 (M : ℤ)) →
        ∑ S : Finset (Fin (Bd + 1)), (-1 : PadicAlgClValuationResidueField d.v) ^ (Bd + 1 - S.card) *
          reducedCharacter d (x + ∑ i ∈ S, h i) = 0

def ReducedCharacterRootsOfUnity : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K]
  [Algebra ka K] (d : AutomorphicLevelData l ka K), OrdinaryLevelHypotheses d → ∀ s : K, hasPolesOnlyAtBase d s →
    reducedCharacter d s = 0 ∨ ∃ n : ℕ, 0 < n ∧ reducedCharacter d s ^ n = 1

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
