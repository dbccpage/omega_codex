import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Young.YoungDiagram

open Finset

namespace Science.ClassicalGroups.LR

variable {n : ℕ}

theorem colLen_le_iff {lam : YoungDiagram} : lam.colLen 0 ≤ n ↔ lam.rowLen n = 0 := by
  rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
  omega

theorem card_eq_sum {lam : YoungDiagram} (h : lam.colLen 0 ≤ n) :
    lam.card = ∑ r ∈ range n, lam.rowLen r := by
  rw [YoungDiagram.card, card_eq_sum_card_fiberwise (f := Prod.fst) (t := range n)]
  · exact sum_congr rfl fun r _ ↦ lam.rowLen_eq_card.symm
  · rintro ⟨i, j⟩ hc
    exact mem_range.2 ((YoungDiagram.mem_iff_lt_colLen.1
      (lam.up_left_mem le_rfl j.zero_le hc)).trans_le h)

end Science.ClassicalGroups.LR
