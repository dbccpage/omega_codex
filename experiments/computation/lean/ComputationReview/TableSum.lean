import FromU0ToComputation.AlgorithmicComplexity

namespace ComputationReview.TableSum

open FromU0ToComputation.AlgorithmicComplexity

-- Each query returns one Boolean entry. The reader may choose its next address from the answer.
inductive Reader where
  | stop (value : Nat)
  | ask (address : List Bool) (no yes : Reader)

def run (table : List Bool → Bool) : Reader → List (List Bool) × Nat
  | .stop value => ([], value)
  | .ask q no yes =>
    let rest := if table q then run table yes else run table no
    (q :: rest.1, rest.2)

theorem same_readings (r : Reader) (f g : List Bool → Bool)
    (agree : ∀ q ∈ (run f r).1, g q = f q) : run g r = run f r := by
  induction r with
  | stop => rfl
  | ask q no yes ihN ihY =>
    cases h : f q <;> simp [run, h] at agree ⊢
    · simp [agree.1, ihN agree.2]
    · simp [agree.1, ihY agree.2]

def total (xs : List (List Bool)) (f : List Bool → Bool) : Nat :=
  (xs.map fun q => (f q).toNat).sum

private theorem agree_sum (xs : List (List Bool)) (f g : List Bool → Bool)
    (agree : ∀ q ∈ xs, f q = g q) : total xs f = total xs g := by
  unfold total
  rw [List.map_congr_left (fun q h => congrArg Bool.toNat (agree q h))]

private def setEntry (f : List Bool → Bool) (key : List Bool) (value : Bool) (q : List Bool) :=
  if q = key then value else f q

private theorem set_sum (xs : List (List Bool)) (f : List Bool → Bool) (key : List Bool)
    (nd : xs.Nodup) (inside : key ∈ xs) :
    total xs (setEntry f key true) = total xs (setEntry f key false) + 1 := by
  induction xs with
  | nil => cases inside
  | cons q qs ih =>
    rw [List.nodup_cons] at nd
    rcases List.mem_cons.mp inside with eq | tail
    · subst q
      have rest := agree_sum qs (setEntry f key true) (setEntry f key false) (by
        intro x hx
        have ne : x ≠ key := fun e => nd.1 (e ▸ hx)
        simp [setEntry, ne])
      simp only [total, List.map_cons, List.sum_cons] at rest ⊢
      rw [rest]
      simp [setEntry, Nat.add_comm]
    · have ne : q ≠ key := fun e => nd.1 (e ▸ tail)
      have rest := ih nd.2 tail
      simp only [total, List.map_cons, List.sum_cons] at rest ⊢
      simp only [setEntry, if_neg ne] at *; omega

-- Correctness is required over all tables, including both ways to change one entry.
theorem every_entry (xs : List (List Bool)) (nd : xs.Nodup) (r : Reader)
    (ok : ∀ f, (run f r).2 = total xs f) (f : List Bool → Bool) :
    ∀ key ∈ xs, key ∈ (run f r).1 := by
  intro key inside
  apply Decidable.byContradiction
  intro missed
  have same (b : Bool) := same_readings r f (setEntry f key b) (by
    intro x hx
    have ne : x ≠ key := fun e => missed (e ▸ hx)
    simp [setEntry, ne])
  have eq : total xs (setEntry f key true) = total xs (setEntry f key false) := by
    rw [← ok, ← ok, same true, same false]
  have diff := set_sum xs f key nd inside
  omega

def scan : List (List Bool) → Nat → Reader
  | [], acc => .stop acc
  | q :: qs, acc => .ask q (scan qs acc) (scan qs (acc+1))

theorem scan_result (xs : List (List Bool)) (f : List Bool → Bool) (acc : Nat) :
    run f (scan xs acc) = (xs, acc + total xs f) := by
  induction xs generalizing acc with
  | nil => simp [run, scan, total]
  | cons q qs ih =>
    cases h : f q <;> simp [scan, run, h, ih, total, Nat.add_assoc]

theorem exact_binary_query_budget (d budget : Nat) :
    (∃ r : Reader, (∀ f, (run f r).2 = total (bitLists d) f) ∧
      ∀ f, (run f r).1.length ≤ budget) ↔ 2 ^ d ≤ budget := by
  constructor
  · rintro ⟨r, ok, bound⟩
    let f := fun _ : List Bool => false
    have h := nodup_length_le_of_subset _ _ (nodup_bitLists d)
      (every_entry (bitLists d) (nodup_bitLists d) r ok f)
    rw [length_bitLists] at h
    exact Nat.le_trans h (bound f)
  · intro h
    exact ⟨scan (bitLists d) 0, fun f => by simp [scan_result], fun f => by
      simpa [scan_result, length_bitLists] using h⟩

-- The ETH toy solver makes two child calls and one addition. A nested table call
-- and a solver call each require entering and resuming the caller.
def work : Nat → Nat → Nat
  | 0, t => t
  | d+1, t => 2 * (work d (t+2) + 2) + 1

theorem work_balance (d t : Nat) : work d t + 5 = 2 ^ d * (t + 2*d + 5) := by
  induction d generalizing t with
  | zero => simp [work]
  | succ d ih =>
    have arg : t + 2 * (d+1) + 5 = (t+2) + 2*d + 5 := by omega
    rw [Nat.pow_succ, Nat.mul_comm (2^d) 2, Nat.mul_assoc, arg, ← ih (t+2)]
    simp only [work]; omega

end ComputationReview.TableSum
