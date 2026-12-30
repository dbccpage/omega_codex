import Gln.AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.Defs

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
abbrev CanonicalBasisIndex (g n : ℕ) : Type := (Fin (3 * g + 2) × Fin (3 * g + 2) × Fin (6 * g + 3)) ⊕ (Fin (3 * g + 2) × Fin n)
def Cu.IsCanonicalBasis {k : Type} [Field k] {n : ℕ} (X : Cu k (n + 1)) (g : ℕ) (x : ℕ → X.L) (y : CanonicalBasisIndex g n → k) : Prop :=
  (∀ j, PoleEx (X.S 0) j (x j) ∨ (x j = 0 ∧ ∀ f, ¬ PoleEx (X.S 0) j f)) ∧
  (∀ j ≤ 2 * g + 1, x j ≠ 0 → ∃ i : Fin n, ValAt (X.S i.succ) (x j) 1 ∧ (∀ i' < i, ValAt (X.S i'.succ) (x j) 0) ∧
    ∀ j', j < j' → j' ≤ 2 * g + 1 → ValAt (X.S i.succ) (x j') 0) ∧
  (∀ j, 2 * g + 2 ≤ j → ∃ a, 1 ≤ a ∧ a < j ∧ x j = x a * x (j - a) ∧ ∀ a', 1 ≤ a' → a' < a → x a' * x (j - a') = 0) ∧
  (∀ i j : Fin (3 * g + 2), x i * x j = ∑ a : Fin (6 * g + 3), y (.inl (i, j, a)) • x a ∧
    ∀ a : Fin (6 * g + 3), x a = 0 → y (.inl (i, j, a)) = 0) ∧
  ∀ (j : Fin (3 * g + 2)) (i : Fin n), ValAt (X.S i.succ) (x j) (y (.inr (j, i)))

end
end LabelledCurveModuli
end G
end PadicSections
