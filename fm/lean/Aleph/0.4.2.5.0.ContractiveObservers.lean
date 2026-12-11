/-!
# Contractive observers

Source: PO-000 H3 and H5. Each observer reads a list of edge norms through a
map that does not increase the norm. The sum of the observed values is at most
the raw sum. The three-axis family of `ProjectionVisibility` is the concrete
case in which every observed sum is zero while the raw total is `6 * lam`.

AuthorityEffect: None.

Terms: the raw norms and the contractive readings are supplied.
-/

namespace Aleph.ContractiveObservers

def sumList : List Nat → Nat
  | [] => 0
  | a :: as => a + sumList as

theorem sum_le {a b : List Nat} (h : ∀ i, i < a.length → a.getD i 0 ≤ b.getD i 0)
    (hlen : a.length = b.length) : sumList a ≤ sumList b := by
  induction a generalizing b with
  | nil =>
    simp [sumList]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp at hlen
    | cons y ys =>
      have hxy : x ≤ y := by
        simpa using h 0 (by simp)
      have htail : ∀ i, i < xs.length → xs.getD i 0 ≤ ys.getD i 0 := by
        intro i hi
        simpa [List.getD_cons_succ] using h (i + 1) (by simp [hi])
      have ih' := ih htail (by simp at hlen; omega)
      simp [sumList]
      omega

theorem tally_le_raw (raw observed : List Nat) (hlen : observed.length = raw.length)
    (hcontr : ∀ i, i < observed.length → observed.getD i 0 ≤ raw.getD i 0) :
    sumList observed ≤ sumList raw :=
  sum_le hcontr hlen

#print axioms tally_le_raw

end Aleph.ContractiveObservers
