import Init
import Ana054Operads.PlanarGraftSystem

/-!
# ANA-005-OPERADS — workflow skeletons, formalized at the level the evidence supports

AuthorityEffect: None. authorized_by: None.

Two bounded formalizations extracted from the `operads_workflows` review
(see `docs/operads_workflows_skeleton_digest.md`):

1. **Track A (pilot / host-checked loop).** A fail-closed outcome algebra.
   In the observed `run.json` records, `completed` is one status among
   several: `certificate_refused`, `representation_refused`,
   `admission_failure` and `artifact_validation_failure` are distinct,
   recorded outcomes, never an absence of a record. `WorkflowOutcome.seq`
   is the sequential composition of two such outcomes: a refusal
   propagates (the first refusal wins), then a witnessed result, then
   `unknown`; only absence + absence yields absence. In particular an
   `unknown` can never be promoted to a certified absence by sequencing.

2. **Track B (mutation-gated contract loop).** A guarded graft over the
   existing `Ana054Operads.PlanarGraftSystem`: if the guard fails, the
   graft is `none` (fail-closed); if it succeeds and produces a tree, the
   root output is preserved, discharged by the system's own
   `output_graft` law. No new graft mathematics is introduced.

Scope fence: these are skeletons of the observed workflows, not a
semantics for the operad system as a whole. The Lean verification status
of this file is stated in the digest and in `paper.md` §10.1, and is not
upgraded here.
-/

namespace Ana054Operads

/-- The refusal kinds observed as distinct `run.json` statuses in Track A.
    A refusal is a value, not a missing record. -/
inductive RefusalKind where
  | certificateRefused
  | representationRefused
  | admissionFailure
  | artifactValidationFailure
  deriving DecidableEq, Repr

/-- The outcome of one host-checked workflow step: a certified absence, a
    witnessed result, a typed refusal, or `unknown` (no outcome was
    established — which is not an absence and not a completion). -/
inductive WorkflowOutcome where
  | certifiedAbsence
  | witnessed
  | refused (r : RefusalKind)
  | unknown
  deriving DecidableEq, Repr

/-- Sequential composition of workflow outcomes, fail-closed: the first
    refusal propagates; otherwise a witnessed result propagates; otherwise
    `unknown` propagates; only absence composed with absence is absence. -/
def WorkflowOutcome.seq : WorkflowOutcome → WorkflowOutcome → WorkflowOutcome
  | .refused r, _ => .refused r
  | _, .refused r => .refused r
  | .witnessed, _ => .witnessed
  | _, .witnessed => .witnessed
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | .certifiedAbsence, .certifiedAbsence => .certifiedAbsence

/-- A refusal on the left propagates through sequencing, unchanged. -/
theorem WorkflowOutcome.seq_refused_left (r : RefusalKind) (x : WorkflowOutcome) :
    WorkflowOutcome.seq (.refused r) x = .refused r := by
  cases x <;> rfl

/-- A refusal on the right propagates through sequencing, provided the
    left outcome is not itself a refusal (when both sides refuse, the
    first refusal wins, by `seq_refused_left`). -/
theorem WorkflowOutcome.seq_refused_right (x : WorkflowOutcome) (r : RefusalKind)
    (hx : ∀ r', x ≠ .refused r') :
    WorkflowOutcome.seq x (.refused r) = .refused r := by
  cases x with
  | certifiedAbsence => rfl
  | witnessed => rfl
  | unknown => rfl
  | refused r' => exact absurd rfl (hx r')

/-- Sequencing never promotes `unknown` to a certified absence, on
    either side. -/
theorem WorkflowOutcome.seq_never_promotes_unknown_to_absence (x : WorkflowOutcome) :
    WorkflowOutcome.seq .unknown x ≠ .certifiedAbsence ∧
    WorkflowOutcome.seq x .unknown ≠ .certifiedAbsence := by
  cases x <;> simp [WorkflowOutcome.seq]

/-- Sequential composition of outcomes is associative. -/
theorem WorkflowOutcome.seq_assoc (a b c : WorkflowOutcome) :
    WorkflowOutcome.seq (WorkflowOutcome.seq a b) c =
    WorkflowOutcome.seq a (WorkflowOutcome.seq b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Track B: graft through a `PlanarGraftSystem` only when `guard`
    accepts the exact graft triple `(t, i, u)`; otherwise `none`.
    This is the Lean shape of the mutation-gated contract loop: every
    guard that can refuse is a function of the exact inputs, and a
    failed guard is a closed failure, not a default graft. -/
def guardedGraft (S : PlanarGraftSystem) (guard : S.Tree → Nat → S.Tree → Bool)
    (t : S.Tree) (i : Nat) (u : S.Tree) : Option S.Tree :=
  if guard t i u then S.graft t i u else none

/-- A false guard makes the guarded graft fail closed. -/
theorem guardedGraft_none_of_guard_false (S : PlanarGraftSystem)
    (guard : S.Tree → Nat → S.Tree → Bool) (t : S.Tree) (i : Nat) (u : S.Tree)
    (h : guard t i u = false) :
    guardedGraft S guard t i u = none := by
  simp [guardedGraft, h]

/-- A successful guarded graft preserves the root output of the tree it
    grafts into, by the graft system's own `output_graft` law. -/
theorem guardedGraft_output (S : PlanarGraftSystem)
    (guard : S.Tree → Nat → S.Tree → Bool) (t : S.Tree) (i : Nat) (u : S.Tree)
    (r : S.Tree) (h : guardedGraft S guard t i u = some r) :
    S.output r = S.output t := by
  by_cases hg : guard t i u = true
  · simp [guardedGraft, hg] at h
    exact S.output_graft h
  · have hf : guard t i u = false := by
      cases hgb : guard t i u with
      | true => exact absurd hgb hg
      | false => rfl
    simp [guardedGraft, hf] at h

/-- The guarded graft, instantiated on the Moscow planar graft system.
    The guard is a parameter: this definition fixes no guard policy. -/
def moscowGuardedGraft (guard : moscowPlanarGraftSystem.Tree → Nat →
    moscowPlanarGraftSystem.Tree → Bool) :
    moscowPlanarGraftSystem.Tree → Nat → moscowPlanarGraftSystem.Tree →
    Option moscowPlanarGraftSystem.Tree :=
  guardedGraft moscowPlanarGraftSystem guard

end Ana054Operads
