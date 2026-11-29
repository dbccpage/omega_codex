import Paper000

namespace Eschaton.FiniteGenesis

def run (acts : List AdmissionAct) : Bool × Bool :=
  acts.foldl (fun state act => applyAct state.1 state.2 act) (false, false)

def succeeds (acts : List AdmissionAct) : Bool := separates (run acts).1 (run acts).2

/-- With one unit per act, two units suffice and every cheaper list fails. -/
theorem two_acts_minimal :
    succeeds [.form, .inst] = true ∧ ∀ acts, acts.length < 2 → succeeds acts = false := by
  refine ⟨form_then_instance_separates, ?_⟩
  intro acts len
  match acts with
  | [] => rfl
  | [a] => exact single_admission_does_not_separate a
  | _ :: _ :: _ =>
    simp at len
    omega

theorem reversed_order_fails : succeeds [.inst, .form] = false := rfl

#print axioms two_acts_minimal
#print axioms reversed_order_fails
end Eschaton.FiniteGenesis
