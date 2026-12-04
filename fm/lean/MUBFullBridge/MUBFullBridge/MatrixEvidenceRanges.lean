import MUBFullBridge.MatrixEvidenceChecks
import MUBFullBridge.CompactCoverGluing

/-!
# Joining matrix receipts at addressed intervals

The task is to establish a matrix receipt at each consecutive index of one
deposited arc. Ranges use an inclusive first index and an exclusive stop. The
comparison class is the addressed row list; cost counts the rows in the range.
-/
namespace MUBFullBridge.MatrixEvidence
open CompactCover

def RangeChecked (rows : List Row) (arc first stop : Nat) : Prop :=
  ∀ index, first ≤ index → index < stop →
    ∃ (p : Payload) (r : Row), rows[index]? = some r ∧ Checked arc index p r

theorem range_single {rows : List Row} {arc i : Nat}
    (h : ∃ (p : Payload) (r : Row), rows[i]? = some r ∧ Checked arc i p r) :
    RangeChecked rows arc i (i+1) := by
  intro j hlo hhi
  obtain rfl : j=i := by omega
  exact h

theorem range_join {rows : List Row} {arc a b c : Nat}
    (left : RangeChecked rows arc a b) (right : RangeChecked rows arc b c) :
    RangeChecked rows arc a c := by
  intro i hlo hhi
  by_cases h : i < b
  · exact left i hlo h
  · exact right i (Nat.le_of_not_gt h) hhi

theorem range_lookup {rows : List Row} {arc n : Nat} (h : RangeChecked rows arc 0 n)
    (hlen : rows.length = n) (i : Nat) (r : Row) (hr : rows[i]? = some r) :
    ∃ p, Checked arc i p r := by
  have hil : i < rows.length := by
    by_contra! h'
    have hnone := List.getElem?_eq_none h'
    rw [hr] at hnone
    contradiction
  obtain ⟨p,r',hi,hc⟩ := h i (Nat.zero_le _) (hlen ▸ hil)
  rw [hr] at hi
  exact ⟨p, (Option.some.inj hi).symm ▸ hc⟩

#print axioms range_single
#print axioms range_join
#print axioms range_lookup
end MUBFullBridge.MatrixEvidence
