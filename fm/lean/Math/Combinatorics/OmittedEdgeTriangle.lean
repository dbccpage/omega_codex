/-
Binary marks, pairwise agree or differ, and XOR.
The manager summary that drops CA is the same on two triples that the full record separates.
No new operation is introduced. OWE-05 is not decided here.
-/
namespace OmittedEdgeTriangle

abbrev Mark := Bool

inductive Req where
  | agree
  | differ
  deriving DecidableEq, Repr

def differBit : Req → Bool
  | .agree => false
  | .differ => true

def holds (r : Req) (x y : Mark) : Bool :=
  match r with
  | .agree => x == y
  | .differ => x != y

structure ReqTriple where
  ab : Req
  bc : Req
  ca : Req
  deriving DecidableEq, Repr

def parity (t : ReqTriple) : Bool :=
  (differBit t.ab ^^ differBit t.bc) ^^ differBit t.ca

structure Marks where
  a : Mark
  b : Mark
  c : Mark
  deriving DecidableEq, Repr

def allHold (t : ReqTriple) (m : Marks) : Bool :=
  (holds t.ab m.a m.b && holds t.bc m.b m.c) && holds t.ca m.c m.a

theorem parity_of_all (t : ReqTriple) (m : Marks) (h : allHold t m = true) : parity t = false := by
  -- Projections do not reduce the Bool matches inside `allHold`. Destructure first.
  rcases t with ⟨ab, bc, ca⟩
  rcases m with ⟨a, b, c⟩
  cases ab <;> cases bc <;> cases ca <;> cases a <;> cases b <;> cases c
  all_goals
    dsimp [allHold, holds, parity, differBit] at h ⊢
    first | rfl | cases h

def witness (t : ReqTriple) : Marks where
  a := false
  b := differBit t.ab
  c := differBit t.ab ^^ differBit t.bc

theorem witness_all (t : ReqTriple) (h : parity t = false) : allHold t (witness t) = true := by
  rcases t with ⟨ab, bc, ca⟩
  cases ab <;> cases bc <;> cases ca
  all_goals
    dsimp [allHold, holds, parity, differBit, witness] at h ⊢
    first | rfl | cases h

theorem joint_iff (t : ReqTriple) : (∃ m : Marks, allHold t m = true) ↔ parity t = false := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h
    exact parity_of_all t m hm
  · intro h
    exact ⟨witness t, witness_all t h⟩

def caseAgree : ReqTriple := ⟨.agree, .agree, .agree⟩
def caseDiffer : ReqTriple := ⟨.agree, .agree, .differ⟩

theorem agree_000 : allHold caseAgree ⟨false, false, false⟩ = true := rfl

theorem differ_each_pair :
    (∃ a b : Mark, holds .agree a b = true) ∧
    (∃ b c : Mark, holds .agree b c = true) ∧
    (∃ c a : Mark, holds .differ c a = true) :=
  ⟨⟨false, false, rfl⟩, ⟨false, false, rfl⟩, ⟨true, false, rfl⟩⟩

theorem differ_not_joint : ¬ ∃ m : Marks, allHold caseDiffer m = true := by
  intro h
  have hp := (joint_iff caseDiffer).mp h
  cases hp

/-- The summary keeps AB and BC and drops CA. -/
structure ManagerSummary where
  ab : Req
  bc : Req
  deriving DecidableEq, Repr

def summary (t : ReqTriple) : ManagerSummary := ⟨t.ab, t.bc⟩

theorem summaries_match : summary caseAgree = summary caseDiffer := rfl

theorem summary_does_not_decide :
    summary caseAgree = summary caseDiffer ∧
    (∃ m : Marks, allHold caseAgree m = true) ∧
    ¬ ∃ m : Marks, allHold caseDiffer m = true :=
  ⟨summaries_match, ⟨⟨false, false, false⟩, agree_000⟩, differ_not_joint⟩

theorem restoring_ca_distinguishes : caseAgree.ca ≠ caseDiffer.ca := by
  intro h
  cases h

def allConfigs : List ReqTriple :=
  [ ⟨.agree, .agree, .agree⟩
  , ⟨.agree, .agree, .differ⟩
  , ⟨.agree, .differ, .agree⟩
  , ⟨.agree, .differ, .differ⟩
  , ⟨.differ, .agree, .agree⟩
  , ⟨.differ, .agree, .differ⟩
  , ⟨.differ, .differ, .agree⟩
  , ⟨.differ, .differ, .differ⟩
  ]

theorem allConfigs_length : allConfigs.length = 8 := rfl

theorem allConfigs_complete (t : ReqTriple) : t ∈ allConfigs := by
  rcases t with ⟨ab, bc, ca⟩
  cases ab <;> cases bc <;> cases ca <;> decide

/-- Even differ-bit parity is the jointly satisfiable half of the eight. -/
theorem satisfiable_count :
    (allConfigs.filter fun t => !parity t).length = 4 := by
  decide

/-- One XOR on the left cycle does not decide the right cycle. Same operation, second application. -/
structure TwoCycles where
  left : ReqTriple
  right : ReqTriple

def leftParity (p : TwoCycles) : Bool := parity p.left

theorem one_xor_misses_the_other_cycle :
    ∃ p q : TwoCycles, leftParity p = leftParity q ∧ parity p.right ≠ parity q.right := by
  refine ⟨⟨caseAgree, caseAgree⟩, ⟨caseAgree, caseDiffer⟩, rfl, ?_⟩
  decide

#print axioms agree_000
#print axioms differ_not_joint
#print axioms summary_does_not_decide
#print axioms restoring_ca_distinguishes
#print axioms joint_iff
#print axioms allConfigs_complete
#print axioms satisfiable_count
#print axioms one_xor_misses_the_other_cycle

end OmittedEdgeTriangle
