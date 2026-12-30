import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeriesEvaluation.ValuesAtPlace
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace DegreeOnePlaceExpansion₂
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def rem (V : HPlace k F) (T f : F) : ℕ → F
  | 0 => f
  | n + 1 => (rem V T f n - algebraMap k F (UniformizerSeriesValues.ev V (rem V T f n))) / T

theorem ser_exists {V : HPlace k F} (hd : V.deg = 1) {T : F} (hT : IsUnif V T) {f : F}
    (hf : V.1.valuation f ≤ 1) : ∃ a : ℕ → k, IsSer V T f a := by
  have hT0 : T ≠ 0 := fun h => Voc_unif_ne_zero V hT (by rw [h, map_zero])
  have key : ∀ n, V.1.valuation (rem V T f n) ≤ 1 ∧
      f - ∑ i ∈ Finset.range n, algebraMap k F (UniformizerSeriesValues.ev V (rem V T f i)) * T ^ i =
        rem V T f n * T ^ n := by
    intro n
    induction n with
    | zero => simp [rem, hf]
    | succ n ih =>
      have h1 := UniformizerSeriesValues.ev_spec hd ih.1
      have h2 := hT.2 _ h1
      constructor
      · simp only [rem]
        rw [map_div₀]
        exact div_le_one_of_le₀ h2 zero_le
      · rw [Finset.sum_range_succ, ← sub_sub, ih.2]
        simp only [rem]
        field_simp
        ring
  refine ⟨fun n => UniformizerSeriesValues.ev V (rem V T f n), fun n => ?_⟩
  rw [(key n).2, map_mul, map_pow]
  exact mul_le_of_le_one_left' (key n).1

end DegreeOnePlaceExpansion₂
end G
end PadicSections

end
