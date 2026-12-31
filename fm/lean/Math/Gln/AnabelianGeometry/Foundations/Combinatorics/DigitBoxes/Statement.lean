import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace CopyPositionConditions

open Finset KummerReductionSourceData PadicSections.G.DigitBackgroundSet

variable {K : Type} [Field K]

def CopiesEndInBlock : Prop :=
  ∀ (X : Src K) (wj : Fin X.J → List (Idx X.J X.t → ℕ)) (f1 f2 : List (Fin 3 → ℕ)) (N : ℕ) (j : Fin X.J),
    offOf X wj f1 N j + N * (wj j).length ≤ (blkOf X wj f1 f2 N).length

def RhoInj : Prop :=
  ∀ (X : Src K) (L B n ta : ℕ), 0 < n → PositionsAdmissible X L B n ta → ∀ (j : Fin X.J) (o l N : ℕ), o + N * l ≤ B →
    ∀ (c1 c2 : Fin N) (x1 x2 : Fin l) (j1 j2 : Fin X.J), j1 ≠ j → j2 ≠ j →
      (ta + (X.la j n).val + o + (c1 : ℕ) * l + (x1 : ℕ) + n - (X.la j1 n).val) % n =
        (ta + (X.la j n).val + o + (c2 : ℕ) * l + (x2 : ℕ) + n - (X.la j2 n).val) % n →
      c1 = c2 ∧ x1 = x2 ∧ j1 = j2

def RhoOff : Prop :=
  ∀ (X : Src K) (L B n ta : ℕ), 0 < n → PositionsAdmissible X L B n ta → ∀ (j : Fin X.J) (o l N : ℕ), o + N * l ≤ B →
    ∀ (c : Fin N) (x : Fin l) (j' : Fin X.J), j' ≠ j →
      (∀ j'', (ta + (X.la j n).val + o + (c : ℕ) * l + (x : ℕ) + n - (X.la j' n).val) % n ∉
        arc n (n - (X.la j'' n).val) L) ∧
      (ta + (X.la j n).val + o + (c : ℕ) * l + (x : ℕ) + n - (X.la j' n).val) % n ∉ arc n ta B

end CopyPositionConditions
end G
end PadicSections
