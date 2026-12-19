/-! Exact append and recall checks on finite record/value archives. -/

namespace CheckedArchive

def Compatible {O Y : Type} (rows : List (O × Y)) : Prop :=
  ∀ p ∈ rows, ∀ q ∈ rows, p.1 = q.1 → p.2 = q.2

instance {O Y : Type} [DecidableEq O] [DecidableEq Y] (rows : List (O × Y)) :
    Decidable (Compatible rows) := by
  unfold Compatible
  infer_instance

def appendChecked {O Y : Type} [DecidableEq O] [DecidableEq Y]
    (old fresh : List (O × Y)) : Option (List (O × Y)) :=
  if Compatible (old ++ fresh) then some (old ++ fresh) else none

theorem append_checked_iff {O Y : Type} [DecidableEq O] [DecidableEq Y]
    (old fresh next : List (O × Y)) :
    appendChecked old fresh = some next ↔
      next = old ++ fresh ∧ Compatible next := by
  constructor
  · intro accepted
    unfold appendChecked at accepted
    split at accepted
    next compatible =>
      cases Option.some.inj accepted
      exact ⟨rfl, compatible⟩
    next => cases accepted
  · rintro ⟨rfl, compatible⟩
    unfold appendChecked
    rw [ite_eq_left compatible]

def SupportsRecall {O Y : Type} (rows : List (O × Y)) (label : O)
    (candidate : Y) : Prop :=
  (label, candidate) ∈ rows ∧ ∀ p ∈ rows, p.1 = label → p.2 = candidate

instance {O Y : Type} [DecidableEq O] [DecidableEq Y] (rows : List (O × Y))
    (label : O) (candidate : Y) : Decidable (SupportsRecall rows label candidate) := by
  unfold SupportsRecall
  infer_instance

def recallChecked {O Y : Type} [DecidableEq O] [DecidableEq Y]
    (rows : List (O × Y)) (label : O) (candidate : Y) : Option Y :=
  if SupportsRecall rows label candidate then some candidate else none

theorem recall_checked_iff {O Y : Type} [DecidableEq O] [DecidableEq Y]
    (rows : List (O × Y)) (label : O) (candidate value : Y) :
    recallChecked rows label candidate = some value ↔
      value = candidate ∧ SupportsRecall rows label value := by
  constructor
  · intro accepted
    unfold recallChecked at accepted
    split at accepted
    next support =>
      cases Option.some.inj accepted
      exact ⟨rfl, support⟩
    next => cases accepted
  · rintro ⟨rfl, support⟩
    unfold recallChecked
    rw [ite_eq_left support]

#print axioms append_checked_iff
#print axioms recall_checked_iff

end CheckedArchive
