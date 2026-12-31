import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Statement

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial
def GroupDeterminesNorms : Prop := ForAllPadicFields fun p _ K _ _ => ∀ x x' : K, x ≠ 0 → x ≠ 1 → x' ≠ 0 → x' ≠ 1 → HasIsomorphicProPGroups p (X * (X - 1) * (X - C x)) (X * (X - 1) * (X - C x')) →
  ∃ y ∈ ({x', 1 - x', x'⁻¹, 1 - x'⁻¹, (1 - x')⁻¹, (1 - x'⁻¹)⁻¹} : Set K), Algebra.norm ℚ_[p] (x / y) ^ (p - 1) = 1 ∧ Algebra.norm ℚ_[p] ((1 - x) / (1 - y)) ^ (p - 1) = 1
def D2 : Prop := ForAllPadicFields fun p _ K _ _ => Module.finrank ℚ_[p] K ≤ 2 → ∀ x : K, x ≠ 0 → x ≠ 1 → {x' : K | HasIsomorphicProPGroups p (X * (X - 1) * (X - C x)) (X * (X - 1) * (X - C x'))}.Finite
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
