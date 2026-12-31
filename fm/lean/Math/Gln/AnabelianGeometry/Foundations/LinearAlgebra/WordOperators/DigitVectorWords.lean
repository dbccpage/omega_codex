import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.TargetDigitWords

noncomputable section

namespace PadicSections
namespace G
namespace WordFromDigits

open KummerReductionSourceData

variable {K : Type} [Field K] {X : Src K}

def mkw (l : List (Fin 3 → ℕ)) (h : ∀ a ∈ l, ∀ w, a w < qq X) : List (SiV X) :=
  l.attach.map (fun a => fun w => ⟨a.1 w, h a.1 a.2 w⟩)

theorem rep_value_mkWord (l : List (Fin 3 → ℕ)) (h : ∀ a ∈ l, ∀ w, a w < qq X) :
    WordOperatorStatements.HasTargetDigitLetters (mkw l h) l := by
  unfold WordOperatorStatements.HasTargetDigitLetters mkw
  rw [List.map_map]
  conv_rhs => rw [← List.attach_map_subtype_val l]
  rfl

theorem word_of_digit_vectors_ne_nil (l : List (Fin 3 → ℕ)) (h : ∀ a ∈ l, ∀ w, a w < qq X) (hl : l ≠ []) :
    mkw l h ≠ [] := by
  unfold mkw
  intro h0
  apply hl
  have := congrArg List.length h0
  simpa using this

theorem repV_map_range_length (e : ℕ → SiV X) (l : List (Fin 3 → ℕ))
    (he : ∀ y (hy : y < l.length), (fun w => (e y w).val) = l.get ⟨y, hy⟩) :
    WordOperatorStatements.HasTargetDigitLetters ((List.range l.length).map e) l := by
  unfold WordOperatorStatements.HasTargetDigitLetters
  apply List.ext_getElem
  · simp
  · intro y h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact he y h2

end WordFromDigits
end G
end PadicSections
