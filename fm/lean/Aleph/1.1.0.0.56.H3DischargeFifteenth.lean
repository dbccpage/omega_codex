/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeFifteenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Fifteenth discharge: two acts, and a rename on one tagged state

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/fifteenth/paper.md`, `lean4/Fifteenth/Compare.lean`,
`lean4/Fifteenth/Rename.lean` (`admission_swap`, `admission_swap_admitted`, `Step15.swap`).

Task: reach the admitted one-term result from the empty unadmitted tag.
Comparison class: the four changes, each of which lands unadmitted, and the separate record act.
Cost measure: the number of those acts.
The unadmitted one-term tag has cost 1.
The admitted one-term tag has cost 2.
The admission field is one bit on the tag. It is not a recorded-pair count.
Core Lean only. No Mathlib.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeFifteenth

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
  rMark : Nat
  sMark : Nat
  admission : Admission
  deriving DecidableEq, Repr

def reaching : Admission := Admission.notAdmitted

def admitted : Admission := Admission.admitted

def start : Tagged := ⟨0, 0, 0, Admission.notAdmitted⟩

def onePlain : Tagged := ⟨1, 0, 0, Admission.notAdmitted⟩

def oneAdmitted : Tagged := ⟨1, 0, 0, admitted⟩

/-- One concrete state: one term, mark on `r`, admitted. -/
def concrete : Tagged := ⟨1, 1, 0, admitted⟩

def exchange (t : Tagged) : Tagged := ⟨t.n, t.sMark, t.rMark, t.admission⟩

def step (t : Tagged) : Kind → Tagged
  | .addTerm => ⟨t.n + 1, t.rMark, t.sMark, reaching⟩
  | .addAssertion => ⟨t.n, t.rMark, t.sMark, reaching⟩
  | .remove => ⟨t.n, t.rMark, t.sMark, reaching⟩
  | .identify => ⟨t.n - 1, t.rMark, t.sMark, reaching⟩
  | .record => ⟨t.n, t.rMark, t.sMark, admitted⟩

def run (t : Tagged) : List Kind → Tagged
  | [] => t
  | k :: ks => run (step t k) ks

theorem two_acts_reach : run start [Kind.addTerm, Kind.record] = oneAdmitted := rfl

theorem plain_one_act : run start [Kind.addTerm] = onePlain := rfl

theorem one_act_does_not (k : Kind) : run start [k] ≠ oneAdmitted := by
  intro h
  cases k with
  | addTerm =>
    exact False.elim (by nomatch congrArg Tagged.admission h)
  | addAssertion =>
    exact False.elim (by nomatch congrArg Tagged.n h)
  | remove =>
    exact False.elim (by nomatch congrArg Tagged.n h)
  | identify =>
    exact False.elim (by nomatch congrArg Tagged.n h)
  | record =>
    exact False.elim (by nomatch congrArg Tagged.n h)

theorem plain_at_least_one (ks : List Kind) (h : run start ks = onePlain) : 1 ≤ ks.length := by
  cases ks with
  | nil =>
    exact False.elim (by nomatch congrArg Tagged.n h)
  | cons _ _ =>
    exact Nat.succ_le_succ (Nat.zero_le _)

theorem admitted_at_least_two (ks : List Kind) (h : run start ks = oneAdmitted) :
    2 ≤ ks.length := by
  cases ks with
  | nil =>
    exact False.elim (by nomatch congrArg Tagged.admission h)
  | cons k ks =>
    cases ks with
    | nil =>
      exact False.elim (one_act_does_not k h)
    | cons _ _ =>
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem plain_minimum :
    run start [Kind.addTerm] = onePlain ∧
      ∀ ks, run start ks = onePlain → 1 ≤ ks.length :=
  ⟨plain_one_act, fun ks h => plain_at_least_one ks h⟩

theorem admitted_minimum :
    run start [Kind.addTerm, Kind.record] = oneAdmitted ∧
      ∀ ks, run start ks = oneAdmitted → 2 ≤ ks.length :=
  ⟨two_acts_reach, fun ks h => admitted_at_least_two ks h⟩

theorem four_kinds_land_unadmitted (t : Tagged) :
    (step t Kind.addTerm).admission = Admission.notAdmitted ∧
      (step t Kind.addAssertion).admission = Admission.notAdmitted ∧
      (step t Kind.remove).admission = Admission.notAdmitted ∧
      (step t Kind.identify).admission = Admission.notAdmitted :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem record_keeps_n (t : Tagged) :
    (step t Kind.record).n = t.n ∧ (step t Kind.record).admission = admitted :=
  ⟨rfl, rfl⟩

theorem admission_swap : reaching = reaching := rfl

theorem admission_swap_admitted : admitted = admitted := rfl

theorem swap_keeps_admission (t : Tagged) : (exchange t).admission = t.admission := rfl

theorem swap_leaves_admitted_on_concrete :
    (exchange concrete).admission = admitted ∧
      (exchange concrete).rMark = 0 ∧
      (exchange concrete).sMark = 1 ∧
      (exchange concrete).n = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

inductive Step15 : Tagged → Tagged → Prop where
  | addTerm (t : Tagged) : Step15 t ⟨t.n + 1, t.rMark, t.sMark, reaching⟩
  | addAssertion (t : Tagged) : Step15 t ⟨t.n, t.rMark, t.sMark, reaching⟩
  | remove (t : Tagged) : Step15 t ⟨t.n, t.rMark, t.sMark, reaching⟩
  | identify (t : Tagged) : Step15 t ⟨t.n - 1, t.rMark, t.sMark, reaching⟩
  | record (t : Tagged) :
      Step15 ⟨t.n, t.rMark, t.sMark, Admission.notAdmitted⟩ ⟨t.n, t.rMark, t.sMark, admitted⟩

theorem Step15.swap {a b : Tagged} (h : Step15 a b) : Step15 (exchange a) (exchange b) := by
  match h with
  | Step15.addTerm u => exact Step15.addTerm (exchange u)
  | Step15.addAssertion u => exact Step15.addAssertion (exchange u)
  | Step15.remove u => exact Step15.remove (exchange u)
  | Step15.identify u => exact Step15.identify (exchange u)
  | Step15.record u => exact Step15.record (exchange u)

end WitnessedDifference.H3DischargeFifteenth
