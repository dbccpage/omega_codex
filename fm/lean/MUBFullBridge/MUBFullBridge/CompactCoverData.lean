import MUBFullBridge.CompactCoverLoader
import MUBFullBridge.CompactCoverGluing

namespace MUBFullBridge.CompactCover
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000

depositArc 0 as l0PosEast
depositArc 1 as l0PosWest
depositArc 2 as l0NegEast
depositArc 3 as l0NegWest
depositArc 4 as l1PosEast
depositArc 5 as l1PosWest
depositArc 6 as l1NegEast
depositArc 7 as l1NegWest

/-- The eight certified counts and maxima are read from the dependent indices,
with each index already tied to its constituent rows. -/
theorem deposited_totals :
    let arcs := [l0PosEast.summary, l0PosWest.summary, l0NegEast.summary, l0NegWest.summary,
      l1PosEast.summary, l1PosWest.summary, l1NegEast.summary, l1NegWest.summary]
    (arcs.map Prod.fst).sum = 40922 ∧
      arcs.foldl (fun m a => max m a.2) 0 = 12499406263806 := by decide +kernel

/-- Concrete probe at the East endpoint `t = -1` of component `(0,+1)`. -/
theorem first_east_endpoint_checked :
    ∃ r ∈ l0PosEast.rows, r.valid = true ∧ r.lo = 0 ∧ 8*r.cube < scale := by
  obtain ⟨r, hm, hv, hlo, _⟩ := l0PosEast.locate (fun i => i ≤ 0) (fun i => 0 ≤ i)
    (fun i => Or.inl (Nat.zero_le i)) (Nat.le_refl 0) (Nat.zero_le _)
  exact ⟨r, hm, hv, Nat.le_zero.mp hlo, Row.cubic_lt_eighth_scaled hv⟩

/-- Raising the stored measurement perturbation by one grid unit fails the
exact ceiling test, even though it would still be a conservative scalar estimate. -/
theorem rejects_first_row_wrong_h_ceiling :
    ((depositedRows% 0 0 1 : List Row).map (fun r => {r with dH := r.dH + 1})).all Row.valid =
      false := by decide +kernel

end MUBFullBridge.CompactCover
