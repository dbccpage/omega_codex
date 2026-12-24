namespace ComputationReview.ClusterTests

/-- Expand one variable's occurrence counts in consecutive clusters into the
    cluster label of each occurrence, in reading order. -/
def visits : Nat → List Nat → List Nat
  | _, [] => []
  | k, n :: ns => List.replicate n k ++ visits (k + 1) ns

def changesAfter (previous : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => (if previous = k then 0 else 1) + changesAfter k ks

def crossings : List Nat → Nat
  | [] => 0
  | k :: ks => changesAfter k ks

def occupied (ns : List Nat) : Nat := ns.countP (· != 0)

private theorem skip_same (k : Nat) (ks : List Nat) (n : Nat) :
    changesAfter k (List.replicate n k ++ ks) = changesAfter k ks := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, changesAfter, ih]

private theorem changes_from_earlier (ns : List Nat) (earlier k : Nat) (before : earlier < k) :
    changesAfter earlier (visits k ns) = occupied ns := by
  induction ns generalizing earlier k with
  | nil => rfl
  | cons n ns ih =>
    cases n with
    | zero =>
      simpa [visits, occupied] using ih earlier (k + 1) (Nat.lt_succ_of_lt before)
    | succ n =>
      simp [visits, List.replicate_succ, changesAfter, Nat.ne_of_lt before, skip_same,
        ih k (k + 1) (Nat.lt_succ_self k), occupied, Nat.add_comm]

/-- A variable using r clusters contributes r - 1 cross-cluster tests.
    Natural subtraction includes the case where the variable never occurs. -/
theorem crossings_eq_occupied_sub_one (k : Nat) (ns : List Nat) :
    crossings (visits k ns) = occupied ns - 1 := by
  induction ns generalizing k with
  | nil => rfl
  | cons n ns ih =>
    cases n with
    | zero => simpa [visits, occupied] using ih (k + 1)
    | succ n =>
      simp [visits, List.replicate_succ, crossings, skip_same,
        changes_from_earlier ns k (k + 1) (Nat.lt_succ_self k), occupied]

/-- Each variable occurrence is represented by its name. The caller lists the
    occurring variables once each when computing the network's total. -/
def incidentBits (variables : List Nat) (clusters : List (List Nat)) : Nat :=
  2 * (variables.map fun v => crossings (visits 0 (clusters.map fun c => c.count v))).sum

theorem incidentBits_eq_support (variables : List Nat) (clusters : List (List Nat)) :
    incidentBits variables clusters =
      2 * (variables.map fun v => (clusters.countP (fun c => c.contains v) - 1)).sum := by
  unfold incidentBits
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  rw [crossings_eq_occupied_sub_one]
  unfold occupied
  rw [List.countP_map]
  apply congrArg (fun n : Nat => n - 1)
  apply List.countP_congr
  intro c _
  simp [List.count_eq_zero]

/-- Reordering four positive unit clauses preserves every assignment verdict. -/
theorem same_unit_answers (value : Nat → Bool) :
    [0, 0, 1, 1].all value = [0, 1, 0, 1].all value := by
  cases h₀ : value 0 <;> cases h₁ : value 1 <;> simp [h₀, h₁]

theorem two_cluster_reordering :
    incidentBits [0, 1] [[0, 0], [1, 1]] = 0 ∧
    incidentBits [0, 1] [[0, 1], [0, 1]] = 4 := by decide

theorem returning_to_a_cluster : crossings [0, 1, 0] = 2 := by decide

end ComputationReview.ClusterTests
