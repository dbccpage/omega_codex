import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.TraceRotation
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.LevelReduction
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RepeatedWords
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.PositionWords
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.LatticeEndomorphismFamilies

noncomputable section

namespace PadicSections
namespace G
namespace DigitLetterLifts

open KummerReductionSourceData TruncatedWittModel

variable {K : Type} [Field K]

def sourceLetterOfDigits (X : Src K) (hq : 0 < qq X) (l : Idx X.J X.t → ℕ) : LetterTuple X := fun idx => ⟨l idx % qq X, Nat.mod_lt _ hq⟩

def targetLetterOfDigits (X : Src K) (hq : 0 < qq X) (l : Fin 3 → ℕ) : SiV X := fun w => ⟨l w % qq X, Nat.mod_lt _ hq⟩

theorem proj_sourceLetterOfDigits (X : Src K) (hq : 0 < qq X) (j : Fin X.J) (l : Idx X.J X.t → ℕ) :
    KummerReductionSourceData.prj X j (sourceLetterOfDigits X hq l) = targetLetterOfDigits X hq (DigitBackgroundSet.prj j l) := rfl

theorem hasSourceDigitLetters_map_sourceLetterOfDigits (X : Src K) (hq : 0 < qq X) (l : List (Idx X.J X.t → ℕ)) (hl : ∀ a ∈ l, ∀ idx, a idx < qq X) :
    WordOperatorStatements.HasSourceDigitLetters (l.map (sourceLetterOfDigits X hq)) l := by
  unfold WordOperatorStatements.HasSourceDigitLetters
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro a ha; funext idx
  simp [sourceLetterOfDigits, Nat.mod_eq_of_lt (hl a ha idx)]

theorem eq_map_sourceLetterOfDigits (X : Src K) (hq : 0 < qq X) (l : List (Idx X.J X.t → ℕ)) (hl : ∀ a ∈ l, ∀ idx, a idx < qq X)
    (u : List (LetterTuple X)) (hu : WordOperatorStatements.HasSourceDigitLetters u l) : u = l.map (sourceLetterOfDigits X hq) := by
  have hinj : Function.Injective (fun (a : LetterTuple X) (idx : Idx X.J X.t) => (a idx).val) := by
    intro a b h; funext idx; exact Fin.ext (congrFun h idx)
  apply List.map_injective_iff.2 hinj
  rw [hu]
  exact (hasSourceDigitLetters_map_sourceLetterOfDigits X hq l hl).symm

theorem hasTargetDigitLetters_map_targetLetterOfDigits (X : Src K) (hq : 0 < qq X) (l : List (Fin 3 → ℕ)) (hl : ∀ a ∈ l, ∀ w, a w < qq X) :
    WordOperatorStatements.HasTargetDigitLetters (l.map (targetLetterOfDigits X hq)) l := by
  unfold WordOperatorStatements.HasTargetDigitLetters
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro a ha; funext w
  simp [targetLetterOfDigits, Nat.mod_eq_of_lt (hl a ha w)]

theorem eq_map_targetLetterOfDigits (X : Src K) (hq : 0 < qq X) (l : List (Fin 3 → ℕ)) (hl : ∀ a ∈ l, ∀ w, a w < qq X)
    (u : List (SiV X)) (hu : WordOperatorStatements.HasTargetDigitLetters u l) : u = l.map (targetLetterOfDigits X hq) := by
  have hinj : Function.Injective (fun (a : SiV X) (w : Fin 3) => (a w).val) := by
    intro a b h; funext w; exact Fin.ext (congrFun h w)
  apply List.map_injective_iff.2 hinj
  rw [hu]
  exact (hasTargetDigitLetters_map_targetLetterOfDigits X hq l hl).symm

def rdN (X : Src K) (nn : ℕ) (d : ℕ → Fin 3 → ℕ) (s t : ℕ → ℕ) (i : ℕ) : List (Idx X.J X.t → ℕ) :=
  PositionWordConcatenation.LettersBetweenPositions (DigitBackgroundSet.uL X nn d) (s i) (t i)

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem psi_down (M : Model W p Sg) : ∀ k (x : M.A (k + 1)), PsiStableImage.psi M k x = WordOperatorAppend.down M k x
  | 0, _ => rfl
  | k + 1, x => by
    show PsiStableImage.psi M k (M.ps (k + 1) x) = WordOperatorAppend.down M k (M.ps (k + 1) x)
    exact psi_down M k _

end DigitLetterLifts
end G
end PadicSections
