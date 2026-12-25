/- UAWD003, extracted byte-exactly 2026-12-24 from
`the_universal_algebra_of_witnessed_distinction/003_univ_alg_wit_diff_response.md`
(renamed from `003_univ_alg_wit_diff_response_v003.md` in PR #1618; blob `e640454b883f551527be61f2f63a6c3b879cb598`)
section 1.7 fenced lean block (4727 bytes,
sha256 3fb5fbca0075acd8b9d4888ed5dfc6de0ab4b29d363c915d554051625a398cc4).
The `#print axioms` block after `end UAWD003` is host-added for the
compiler receipt; everything above it is the extracted source.
AuthorityEffect: None. -/

import Init

namespace UAWD003

inductive Side : Type
  | a | b
  deriving DecidableEq, Repr

structure RelInterp where
  Obs : Type
  forget : Side → Obs → Prop
  lift : Obs → Side → Prop

def collapse : RelInterp where
  Obs := Unit
  forget := fun _ _ => True
  lift := fun _ _ => False

def split : RelInterp where
  Obs := Side
  forget := fun s o => s = o
  lift := fun o s => o = s

def kernel (I : RelInterp) (x y : Side) : Prop :=
  ∀ o : I.Obs, I.forget x o ↔ I.forget y o

def recovers (I : RelInterp) : Prop :=
  ¬ kernel I Side.a Side.b

def nonvacuous (I : RelInterp) : Prop :=
  (∃ o : I.Obs, I.forget Side.a o) ∧
  (∃ o : I.Obs, I.forget Side.b o)

theorem collapse_nonvacuous : nonvacuous collapse := by
  constructor <;> exact ⟨(), trivial⟩

theorem split_nonvacuous : nonvacuous split := by
  constructor
  · exact ⟨Side.a, rfl⟩
  · exact ⟨Side.b, rfl⟩

theorem collapse_kernel : kernel collapse Side.a Side.b := by
  intro o
  exact Iff.rfl

theorem split_not_kernel : ¬ kernel split Side.a Side.b := by
  intro h
  have h2 : Side.b = Side.a := (h Side.a).mp rfl
  cases h2

theorem split_recovers : recovers split := split_not_kernel

theorem collapse_not_recovers : ¬ recovers collapse := by
  intro h
  exact h collapse_kernel

theorem finite_underdetermination :
    nonvacuous collapse ∧ nonvacuous split ∧
    kernel collapse Side.a Side.b ∧ ¬ kernel split Side.a Side.b ∧
    recovers split ∧ ¬ recovers collapse := by
  exact ⟨collapse_nonvacuous, split_nonvacuous, collapse_kernel,
    split_not_kernel, split_recovers, collapse_not_recovers⟩

/-- Conditional residual branch. -/
def ResidualRepair (R : Type) : Prop :=
  ∃ (rho : Side → R) (read : R → Option Side),
    ∀ s, read (rho s) = some s

theorem residuals_injective {R : Type} (rho : Side → R)
    (read : R → Option Side) (h : ∀ s, read (rho s) = some s) :
    rho Side.a ≠ rho Side.b := by
  intro heq
  have ha := h Side.a
  have hb := h Side.b
  rw [heq] at ha
  have hsome : some Side.a = some Side.b := ha.symm.trans hb
  have hab : Side.a = Side.b := by
    injection hsome
  cases hab

theorem no_unit_repair : ¬ ResidualRepair Unit := by
  rintro ⟨rho, read, h⟩
  exact (residuals_injective rho read h) (Subsingleton.elim _ _)

theorem no_empty_repair : ¬ ResidualRepair Empty := by
  rintro ⟨rho, read, h⟩
  exact Empty.elim (rho Side.a)

def sideToBool : Side → Bool
  | Side.a => false
  | Side.b => true

def boolToOpt : Bool → Option Side
  | false => some Side.a
  | true => some Side.b

theorem bool_repair : ResidualRepair Bool := by
  refine ⟨sideToBool, boolToOpt, ?_⟩
  intro s
  cases s <;> rfl

theorem minimal_residual_repair :
    ResidualRepair Bool ∧ ¬ ResidualRepair Unit ∧ ¬ ResidualRepair Empty :=
  ⟨bool_repair, no_unit_repair, no_empty_repair⟩

/-- Raw IR: malformed and stuck terms are representable. -/
inductive RawTerm : Type
  | cfg (s : Side)
  | pub
  | res (s : Side)
  | forget (t : RawTerm)
  | residual (t : RawTerm)
  | read (t : RawTerm)
  | stuck
  deriving DecidableEq, Repr

inductive WF : RawTerm → Prop
  | cfg (s : Side) : WF (.cfg s)
  | pub : WF .pub
  | res (s : Side) : WF (.res s)
  | forget (s : Side) : WF (.forget (.cfg s))
  | residual (s : Side) : WF (.residual (.cfg s))
  | read (s : Side) : WF (.read (.res s))

def eval : RawTerm → Option RawTerm
  | .cfg s => some (.cfg s)
  | .pub => some .pub
  | .res s => some (.res s)
  | .stuck => none
  | .forget t =>
      match eval t with
      | some (.cfg _) => some .pub
      | _ => none
  | .residual t =>
      match eval t with
      | some (.cfg s) => some (.res s)
      | _ => none
  | .read t =>
      match eval t with
      | some (.res s) => some (.cfg s)
      | _ => none

def observe (t : RawTerm) : Option Unit :=
  match eval t with
  | some (.cfg _) => some ()
  | some .pub => some ()
  | _ => none

inductive Cfg : Type
  | a | b
  deriving DecidableEq, Repr

def sideOf : Cfg → Side
  | .a => Side.a
  | .b => Side.b

def lower : Cfg → RawTerm
  | x => .cfg (sideOf x)

theorem lowering_wf (x : Cfg) : WF (lower x) := by
  cases x <;> exact WF.cfg _

theorem lowering_observes (x : Cfg) : observe (lower x) = some () := by
  cases x <;> rfl

theorem forget_eval (x : Cfg) :
    eval (.forget (lower x)) = some .pub := by
  cases x <;> rfl

theorem residual_eval (x : Cfg) :
    eval (.residual (lower x)) = some (.res (sideOf x)) := by
  cases x <;> rfl

theorem readback_eval (x : Cfg) :
    eval (.read (.res (sideOf x))) = some (lower x) := by
  cases x <;> rfl

theorem stuck_representable : eval RawTerm.stuck = none := rfl

theorem read_pub_stuck : eval (.read .pub) = none := rfl

end UAWD003

-- Host-added axiom audit (not in extracted source).
#print axioms UAWD003.collapse_nonvacuous
#print axioms UAWD003.split_nonvacuous
#print axioms UAWD003.collapse_kernel
#print axioms UAWD003.split_not_kernel
#print axioms UAWD003.split_recovers
#print axioms UAWD003.collapse_not_recovers
#print axioms UAWD003.finite_underdetermination
#print axioms UAWD003.residuals_injective
#print axioms UAWD003.no_unit_repair
#print axioms UAWD003.no_empty_repair
#print axioms UAWD003.bool_repair
#print axioms UAWD003.minimal_residual_repair
#print axioms UAWD003.lowering_wf
#print axioms UAWD003.lowering_observes
#print axioms UAWD003.forget_eval
#print axioms UAWD003.residual_eval
#print axioms UAWD003.readback_eval
#print axioms UAWD003.stuck_representable
#print axioms UAWD003.read_pub_stuck
