import AutoPFinite.Values

namespace AutoPFinite

def canonical [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => let tail := canonical xs; if x ∈ tail then tail else x :: tail
def selection (p : α → Bool) (xs : List α) := xs.filter p
def projection [DecidableEq β] (f : α → β) (xs : List α) := canonical (xs.map f)
def union [DecidableEq α] (xs ys : List α) := canonical (xs ++ ys)
def equijoin [DecidableEq γ] (on : α → β → Bool) (project : α → β → γ)
    (xs : List α) (ys : List β) :=
  canonical (xs.flatMap fun x => (ys.filter (on x)).map (project x))

@[simp] theorem canonical_membership [DecidableEq α] (a : α) (xs : List α) :
    a ∈ canonical xs ↔ a ∈ xs := by
  induction xs generalizing a with
  | nil => simp [canonical]
  | cons x xs ih =>
    simp only [canonical]
    split
    next h => simp_all [List.mem_cons]
    next => simp [List.mem_cons, ih]

theorem canonical_nodup [DecidableEq α] (xs : List α) : (canonical xs).Nodup := by
  induction xs with
  | nil => simp [canonical]
  | cons x xs ih =>
    simp only [canonical]
    split <;> simp_all

theorem selection_membership (a : α) (p : α → Bool) (xs : List α) :
    a ∈ selection p xs ↔ a ∈ xs ∧ p a = true := by simp [selection]

theorem projection_membership [DecidableEq β] (b : β) (f : α → β) (xs : List α) :
    b ∈ projection f xs ↔ ∃ a ∈ xs, f a = b := by simp [projection]

theorem projection_nodup [DecidableEq β] (f : α → β) (xs : List α) :
    (projection f xs).Nodup := canonical_nodup _

theorem union_membership [DecidableEq α] (a : α) (xs ys : List α) :
    a ∈ union xs ys ↔ a ∈ xs ∨ a ∈ ys := by simp [union]

theorem equijoin_membership [DecidableEq γ] (c : γ) (on : α → β → Bool)
    (project : α → β → γ) (xs : List α) (ys : List β) :
    c ∈ equijoin on project xs ys ↔
      ∃ x ∈ xs, ∃ y ∈ ys, on x y = true ∧ project x y = c := by
  simp [equijoin, List.mem_flatMap, List.mem_filter, and_assoc]

def collect (f : α → Result (List β)) : List α → Result (List β)
  | [] => .ok []
  | x :: xs => do
    let a ← f x
    let b ← collect f xs
    pure (a ++ b)

theorem collect_spec (f : α → Result (List β)) (g : α → List β) (xs : List α)
    (h : ∀ x ∈ xs, f x = .ok (g x)) : collect f xs = .ok (xs.flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [collect, h x (by simp), List.flatMap_cons]
    rw [ih (fun a ha => h a (by simp [ha]))]
    rfl

def checkedSum (xs : List Nat) : Result (Cell .nat) := checkedNat xs.sum

theorem sum_success (xs : List Nat) (v : Cell .nat) (h : checkedSum xs = .ok v) :
    v.val = xs.sum ∧ xs.sum < 2^64 := checked_nat_success h

theorem sum_empty : checkedSum [] = .ok ⟨0, by decide⟩ := rfl

/- Preserve left-to-right failure priority: an overflowing partial sum stops
   before invoking the key expression for a later row. -/
def sumM (key : α → Result (Cell .nat)) : List α → Cell .nat → Result (Cell .nat)
  | [], acc => .ok acc
  | row :: rows, acc => do
    let n ← key row
    let next ← checkedNat (acc.val + n.val)
    sumM key rows next

/- Reject a repeated tuple before evaluating keys for subsequent rows. -/
def keysM (key : α → Result (List Nat)) : List α → List (List Nat × α) → Result (List (List Nat × α))
  | [], acc => .ok acc
  | row :: rows, acc => do
    let k ← key row
    if acc.any (fun old => decide (old.1 = k)) then .error .refused
    else keysM key rows (acc ++ [(k, row)])

def checkedCount (xs : List α) : Result (Cell .nat) := checkedNat xs.length
theorem count_success (xs : List α) (v : Cell .nat) (h : checkedCount xs = .ok v) :
    v.val = xs.length ∧ xs.length < 2^64 := checked_nat_success h
theorem count_empty : checkedCount ([] : List α) = .ok ⟨0, by decide⟩ := rfl

/- The supplied key order is the usual lexicographic Nat tuple comparison.
   The reference performs all comparisons, independently of Rust's insertion
   sort. Its successful minimum has an executable all-rows certificate. -/
def keyLE (a b : List Nat) : Bool := compare a b != .gt
def keysDistinct (xs : List (List Nat × α)) : Bool :=
  decide (xs.Pairwise fun a b => a.1 ≠ b.1)
def leastCandidate (xs : List (List Nat × α)) : Option (List Nat × α) :=
  xs.find? fun candidate => xs.all fun row => keyLE candidate.1 row.1

def chooseMin (xs : List (List Nat × α)) : Result (Option α) :=
  if keysDistinct xs then
    match xs with
    | [] => .ok none
    | _ :: _ =>
      match leastCandidate xs with
      | some (_, v) => .ok (some v)
      | none => .error .refused
  else .error .refused

theorem minimum_empty : chooseMin ([] : List (List Nat × α)) = .ok none := rfl

theorem minimum_rejects_duplicate_key (xs : List (List Nat × α))
    (h : keysDistinct xs = false) : chooseMin xs = .error .refused := by
  simp [chooseMin, h]

theorem minimum_success (xs : List (List Nat × α)) (v : α)
    (h : chooseMin xs = .ok (some v)) :
    keysDistinct xs = true ∧ ∃ key, (key, v) ∈ xs ∧
      ∀ row ∈ xs, keyLE key row.1 = true := by
  unfold chooseMin at h
  split at h
  next hd =>
    refine ⟨hd, ?_⟩
    cases xs with
    | nil => cases h
    | cons x xs =>
      cases he : leastCandidate (x :: xs) with
      | none => simp [he] at h
      | some pair =>
        rcases pair with ⟨key, value⟩
        simp [he] at h
        subst value
        have hm := List.mem_of_find?_eq_some he
        have hp := List.find?_some he
        exact ⟨key, hm, by simpa using hp⟩
  next => cases h

def keyGuard (indices : List Nat) (rows : List (Cells fs)) : Result (List (Cells fs)) :=
  let keys := rows.map fun r => indices.map fun i => r.data[i]?.getD 0
  if keys.eraseDups.length == rows.length then .ok rows else .error .refused

theorem key_guard_success (indices : List Nat) (rows result : List (Cells fs))
    (h : keyGuard indices rows = .ok result) : result = rows := by
  dsimp only [keyGuard] at h
  split at h
  next => cases h; rfl
  next => cases h

end AutoPFinite
