namespace ComputationReview.OrderedSearch

inductive Tree where
  | leaf (passes : Bool)
  | fork (left right : Tree)
deriving Repr, DecidableEq

def Tree.leaves : Tree → List Bool
  | .leaf b => [b]
  | .fork l r => l.leaves ++ r.leaves

def Tree.height : Tree → Nat
  | .leaf _ => 0
  | .fork l r => max l.height r.height + 1

structure Report where
  hit : Bool
  tested : List Bool
  deferred : List Tree
  visits : Nat

/-- Scan from the left. Deferred subtrees appear in the order in which they would be resumed. -/
def scan : Tree → Report
  | .leaf b => ⟨b, [b], [], 1⟩
  | .fork l r =>
    let a := scan l
    if a.hit then ⟨true, a.tested, a.deferred ++ [r], a.visits + 1⟩
    else
      let b := scan r
      ⟨b.hit, a.tested ++ b.tested, b.deferred, 1 + a.visits + b.visits⟩

theorem exhausted (t : Tree) (h : (scan t).hit = false) : (scan t).deferred = [] := by
  induction t with
  | leaf => rfl
  | fork l r _ ir =>
    cases e : (scan l).hit <;> simp [scan, e] at h ⊢
    exact ir h

theorem partition (t : Tree) :
    (scan t).tested ++ (scan t).deferred.flatMap Tree.leaves = t.leaves := by
  induction t with
  | leaf => rfl
  | fork l r il ir =>
    cases e : (scan l).hit with
    | false =>
      have done := exhausted l e
      simp [done] at il
      simp [scan, e, Tree.leaves, List.append_assoc, il, ir]
    | true =>
      simp [scan, e, Tree.leaves, List.flatMap_append, ← List.append_assoc, il]

theorem verdict (t : Tree) : (scan t).hit = t.leaves.any id := by
  induction t with
  | leaf b => cases b <;> rfl
  | fork l r il ir =>
    cases e : (scan l).hit <;> simp [scan, Tree.leaves, e, ← il, ← ir]

theorem visit_balance (t : Tree) :
    (scan t).visits + 1 = 2 * (scan t).tested.length + (scan t).deferred.length := by
  induction t with
  | leaf => rfl
  | fork l r il ir =>
    cases e : (scan l).hit with
    | false =>
      have done := exhausted l e
      simp [done] at il
      simp [scan, e]; omega
    | true => simp [scan, e]; omega

theorem deferred_bound (t : Tree) : (scan t).deferred.length ≤ t.height := by
  induction t with
  | leaf => exact Nat.le_refl 0
  | fork l r il ir =>
    cases e : (scan l).hit <;> simp [scan, e, Tree.height] <;> omega

theorem visit_bound (t : Tree) :
    (scan t).visits + 1 ≤ 2 * (scan t).tested.length + t.height := by
  rw [visit_balance]
  exact Nat.add_le_add_left (deferred_bound t) _

def early : Nat → Tree
  | 0 => .leaf true
  | d+1 => .fork (early d) (.leaf false)

theorem sharp (d : Nat) : (scan (early d)).hit = true ∧ (scan (early d)).tested = [true] ∧
    (early d).height = d ∧ (scan (early d)).visits = d+1 := by
  induction d with
  | zero => decide
  | succ d ih =>
    obtain ⟨hit, tested, height, visits⟩ := ih
    simp [early, scan, Tree.height, hit, tested, height, visits]

end ComputationReview.OrderedSearch
