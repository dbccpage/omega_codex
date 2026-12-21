/-
  UnorderedPairs.lean

  Zero-Mathlib Lean reconstruction of the unordered-terminal-pair count of
  `007_quantum_computing` (paper.md, "Resource accounts"): M terminals give
  M (M - 1) / 2 unordered pairs. The recorded values 6, 3, and 0 at M = 4, 3, 1
  are the Python check `unordered_pairs`. The general positivity theorem is
  for every M >= 2; positivity at one M is not positivity at every M, and
  this is not the octahedron puncture mass.

  AuthorityEffect: None.
-/

namespace UnorderedPairs

def unorderedPairs (m : Nat) : Nat := m * (m - 1) / 2

theorem unordered_pairs_values :
    unorderedPairs 4 = 6 ∧ unorderedPairs 3 = 3 ∧ unorderedPairs 1 = 0 := by
  decide

theorem unordered_pairs_pos (m : Nat) (hm : 2 ≤ m) : 0 < unorderedPairs m := by
  have h1 : 2 ≤ m * (m - 1) := by
    have h2 : 1 ≤ m - 1 := by omega
    calc 2 = 2 * 1 := rfl
      _ ≤ m * (m - 1) := Nat.mul_le_mul hm h2
  exact Nat.div_pos h1 (by omega)

end UnorderedPairs
