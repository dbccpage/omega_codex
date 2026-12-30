import Mathlib

namespace FiniteCoverTheory.DivisibilityMarkings
open Real

open Classical in
noncomputable def window (L : ℝ) : Finset ℕ := {p ∈ Finset.Icc ⌈exp L⌉₊ ⌊exp (1 / 2) * exp L⌋₊ | p.Prime}

open Classical in
def HasRoots (n : ℕ) (Split : ℕ → Prop) : Prop := ∀ κ : ℝ, 1 ≤ κ → ∃ (P : ℝ) (F : Polynomial ℤ),
  κ ≤ P ∧ Irreducible F ∧ 0 < F.natDegree ∧ F.natDegree ≤ P ∧ (∀ k, |(F.coeff k : ℝ)| ≤ exp (exp (P / κ))) ∧
  κ * {p ∈ window P | Split p ∧ Nat.card {z : ZMod p // F.aeval z = 0} < n}.card ≤ (window P).card

end FiniteCoverTheory.DivisibilityMarkings
