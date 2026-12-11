/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountFifteenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Fifteenth seed: reaching leaves the result unadmitted

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/fifteenth/paper.md` (D5, D6, C-A1), `lean4/Fifteenth/Compare.lean`
(`every_reached_can_be_admitted`, `step_reaches_not_admitted`, `r_admission_is_s_result`),
`lean4/Fifteenth/Step.lean`.

Task: reach the one-term result with admission recorded, starting from the empty unadmitted result.
Comparison class: the four fifteenth changes, each of which lands unadmitted, together with the
separate act of recording admission.
Cost measure: the number of those acts.
The four changes leave the result unadmitted. Recording admission is not one of them.
Admission is one field of the result, so it does not name `r` or `s`.
The unadmitted one-term result has cost 1, equal to its size.
The admitted one-term result has cost 2, which is not its size.
Core Lean only. No Mathlib, no proof placeholder, no declared postulate.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountFifteenth

inductive Admission where
  | notAdmitted
  | admitted
  deriving DecidableEq, Repr

inductive Kind where
  | addTerm
  | addAssertion
  | remove
  | identify
  | record
  deriving DecidableEq, Repr

structure Tagged where
  n : Nat
  admission : Admission
  deriving DecidableEq, Repr

def reaching : Admission := .notAdmitted

def start : Tagged := ⟨0, .notAdmitted⟩
def onePlain : Tagged := ⟨1, .notAdmitted⟩
def oneAdmitted : Tagged := ⟨1, .admitted⟩

def step (s : Tagged) : Kind → Tagged
  | .addTerm => ⟨s.n + 1, reaching⟩
  | .addAssertion => ⟨s.n, reaching⟩
  | .remove => ⟨s.n, reaching⟩
  | .identify => ⟨s.n - 1, reaching⟩
  | .record => ⟨s.n, .admitted⟩

def run (s : Tagged) : List Kind → Tagged
  | [] => s
  | k :: ks => run (step s k) ks

theorem four_kinds_land_unadmitted (s : Tagged) :
    (step s .addTerm).admission = .notAdmitted ∧
      (step s .addAssertion).admission = .notAdmitted ∧
      (step s .remove).admission = .notAdmitted ∧
      (step s .identify).admission = .notAdmitted := by
  simp [step, reaching]

theorem record_is_not_a_kind (s : Tagged) :
    step s .addTerm ≠ ⟨s.n, .admitted⟩ ∧
      step s .addAssertion ≠ ⟨s.n, .admitted⟩ ∧
      step s .remove ≠ ⟨s.n, .admitted⟩ ∧
      step s .identify ≠ ⟨s.n, .admitted⟩ := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have h' : Admission.notAdmitted = Admission.admitted := congrArg Tagged.admission h
    exact Admission.noConfusion h'

/-- The record names no relation: one admission field covers the result. -/
theorem admission_names_no_relation (q : Bool) :
    oneAdmitted.admission = .admitted := by
  cases q <;> rfl

theorem path_plain : run start [Kind.addTerm] = onePlain := by
  simp [run, step, start, onePlain, reaching]

theorem path_admitted : run start [Kind.addTerm, Kind.record] = oneAdmitted := by
  simp [run, step, start, oneAdmitted, reaching]

theorem plain_minimum :
    run start [Kind.addTerm] = onePlain ∧
      ∀ ks, run start ks = onePlain → 1 ≤ ks.length := by
  refine ⟨path_plain, ?_⟩
  intro ks h
  cases ks with
  | nil =>
    simp [run] at h
    exact absurd h (by decide : start ≠ onePlain)
  | cons _ _ =>
    exact Nat.succ_le_succ (Nat.zero_le _)

theorem admitted_minimum :
    run start [Kind.addTerm, Kind.record] = oneAdmitted ∧
      ∀ ks, run start ks = oneAdmitted → 2 ≤ ks.length := by
  refine ⟨path_admitted, ?_⟩
  intro ks h
  cases ks with
  | nil =>
    simp [run] at h
    exact absurd h (by decide : start ≠ oneAdmitted)
  | cons k ks =>
    cases ks with
    | nil =>
      cases k <;> simp [run, step, start, oneAdmitted, reaching] at h
    | cons _ _ =>
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem admitted_cost_is_not_the_size :
    oneAdmitted.n = 1 ∧ ∀ ks, run start ks = oneAdmitted → 2 ≤ ks.length :=
  ⟨rfl, fun ks h => (admitted_minimum.2 ks h)⟩

end WitnessedDifference.H3AccountFifteenth
