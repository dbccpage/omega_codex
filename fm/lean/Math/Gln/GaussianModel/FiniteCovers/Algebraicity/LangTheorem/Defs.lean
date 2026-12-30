import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.DitheredCells
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.TwistsTranslates
open scoped FiniteCoverTheory.Flags

namespace FiniteCoverTheory.DivisibilityMarkings
open Shtuka₂ FiniteCoverTheory.Flags Filter Packing

inductive IsPositiveClassicalCombination (S : System) {A : Type} [AddCommGroup A] (r : ℕ) : ℝ → S.Flag A → Prop
  | cell {a q} : 0 ≤ a → IsCell q r → IsPositiveClassicalCombination S r a ((a : ℝ) • (S.read q + S.whole A (-1)))
  | add {a b y z} : IsPositiveClassicalCombination S r a y → IsPositiveClassicalCombination S r b z → IsPositiveClassicalCombination S r (a + b) (y + z : GaussianFoundations.Flag _)

section
variable {S : System} {A : Type} [AddCommGroup A] [Finite A] {r : ℕ} {a : ℝ}

theorem isPositiveClassicalCombination_quot (h : 0 ≤ a) (H : AddSubgroup A) : IsPositiveClassicalCombination S r a ((a : ℝ) • (S.quot H + S.whole A (-1))) :=
  .cell h ((isCell_leftRel H).mono r.zero_le)

theorem isPositiveClassicalCombination_whole (h : 0 ≤ a) : IsPositiveClassicalCombination S r a ((a : ℝ) • S.whole A (-1)) := by
  have k := isPositiveClassicalCombination_quot (S := S) (A := A) (r := r) h ⊤
  rwa [S.quot_top, ← S.whole_zero, S.whole_add_whole, zero_add] at k

end

def Marks.IsClassical {I : Index} {G : Type} {W : Ground G} {A : FinAb I} (C : Marks W A) : Prop :=
  ∃ r : I → ℕ, (I.Tame fun i => r i) ∧ ∀ᶠ i in I.𝒰, ∀ v, IsPositiveClassicalCombination W.toSystem (r i) (C.weight.val i v) (C.flag i v)

end FiniteCoverTheory.DivisibilityMarkings
