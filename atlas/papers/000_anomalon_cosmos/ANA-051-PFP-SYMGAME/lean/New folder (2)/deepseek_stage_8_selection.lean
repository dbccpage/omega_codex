namespace Stage8Selection

inductive AuthorityEffect where
  | none
deriving DecidableEq, BEq, Repr

structure Candidate where
  id : Nat
deriving DecidableEq, BEq, Repr

structure Obstruction where
  candidate : Candidate
  isOpen : Bool
deriving DecidableEq, BEq, Repr

inductive SelectionResult where
  | selected (c : Candidate)
  | needsMasterTurn
  | noSurvivor
deriving DecidableEq, BEq, Repr

def stage8Name : String := "selection"
def stage8Executor : String := "host"
def stage8Seat : String := "seat_the_master"
def stage8Version : String := "pfp-staged.0.3"
def stage8DerivedUnderPolicy : String := "SPK-001"
def stage8Requires : List Nat := [5, 7]
def stage8AuthorityEffect : AuthorityEffect := .none
def selectionNeedsMasterTurnCode : String := "SELECTION_NEEDS_MASTER_TURN"

def hasOpenObstruction (obs : List Obstruction) (c : Candidate) : Bool :=
  obs.any (fun o => (o.candidate == c) && o.isOpen)

def survivors (stage5 : List Candidate) (stage7 : List Obstruction) : List Candidate :=
  stage5.filter (fun c => !hasOpenObstruction stage7 c)

def select (stage5 : List Candidate) (stage7 : List Obstruction) : SelectionResult :=
  match survivors stage5 stage7 with
  | [] => .noSurvivor
  | [c] => .selected c
  | _ :: _ :: _ => .needsMasterTurn

def isRejection : SelectionResult → Bool
  | .selected _ => false
  | .needsMasterTurn => false
  | .noSurvivor => false

theorem survivors_subset_stage5
    (stage5 : List Candidate) (stage7 : List Obstruction) (c : Candidate)
    (h : c ∈ survivors stage5 stage7) :
    c ∈ stage5 := by
  sorry

theorem survivors_exclude_open_obstruction
    (stage5 : List Candidate) (stage7 : List Obstruction) (c : Candidate)
    (h : c ∈ survivors stage5 stage7) :
    hasOpenObstruction stage7 c = false := by
  sorry

theorem select_single_survivor
    (stage5 : List Candidate) (stage7 : List Obstruction) (c : Candidate)
    (h : survivors stage5 stage7 = [c]) :
    select stage5 stage7 = SelectionResult.selected c := by
  simp [select, h]

theorem select_no_survivors
    (stage5 : List Candidate) (stage7 : List Obstruction)
    (h : survivors stage5 stage7 = []) :
    select stage5 stage7 = SelectionResult.noSurvivor := by
  simp [select, h]

theorem select_many_survivors_needs_master_turn
    (stage5 : List Candidate) (stage7 : List Obstruction)
    (h : 2 ≤ (survivors stage5 stage7).length) :
    select stage5 stage7 = SelectionResult.needsMasterTurn := by
  sorry

theorem select_no_rejection
    (stage5 : List Candidate) (stage7 : List Obstruction) :
    isRejection (select stage5 stage7) = false := by
  cases h : select stage5 stage7 with
  | selected c => rfl
  | needsMasterTurn => rfl
  | noSurvivor => rfl

end Stage8Selection

