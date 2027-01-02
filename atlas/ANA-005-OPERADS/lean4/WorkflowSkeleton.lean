import Init
import Ana054Operads.PlanarGraftSystem

/-!
# ANA-005-OPERADS — workflow skeletons, repaired (PR #2020 review)

AuthorityEffect: None. authorized_by: None.

This file formalizes, at the level the evidence supports, the workflow
skeletons extracted in `docs/operads_workflows_skeleton_digest.md`.
The PR #2020 review (REQUEST CHANGES) required three semantic repairs,
all implemented here:

1. **Three composition semantics, not one.** The original `seq`
   (refused > witnessed > unknown > certifiedAbsence) is an *evidence
   aggregation* operation: it answers "does any witness exist, or was
   anything refused?" It is **not** a fail-closed sequencing of
   required obligations — under it, `witnessed` composed with
   `unknown` is `witnessed`, which loses an unresolved obligation.
   It is retained, renamed `agg`, with that contract stated. Two
   further operations carry the other semantics: `obl` (required-
   obligation composition: a composite is discharged only if every
   component is) and `seqExec` (sequential execution: a later step's
   outcome counts only when the earlier step was discharged or
   refused, in which case execution never reaches it).

2. **Outcomes are demand-indexed.** An unindexed outcome is a *lossy
   summary* of a `DemandOutcome` assignment, obtained by folding `obl`
   over a stated list of demands (`summarize`). A summary does not
   independently authorize completion: `summarize` over a list that
   omits a demand says nothing about that demand
   (`summarize_omits_demand`), and a witness for one demand does not
   discharge an unknown for another (`counterexample_two_demands`).

3. **`guardedGraft` is a guarded composition primitive, not a
   formalization of mutation testing.** Mutation testing gets its own
   small evidence contract (`MutationKill`), which states exactly
   what a kill establishes: sensitivity of one named suite to one
   named mutation, with restoration. It does not establish guard
   correctness in general.

Scope fence: finite examples below are counterexamples and instances
on stated finite carriers. They are not a semantics for the operad
system as a whole, not a workflow engine, and not a claim about the
historical Rust/Python checkers, whose correctness no Lean owner here
establishes.
-/

namespace Ana054Operads

/-- The refusal kinds observed as distinct `run.json` statuses in
    Track A. A refusal is a value, not a missing record. -/
inductive RefusalKind where
  | certificateRefused
  | representationRefused
  | admissionFailure
  | artifactValidationFailure
  deriving DecidableEq, Repr

/-- The outcome of one workflow step, *for one stated demand*: a
    certified absence, a witnessed result, a typed refusal, or
    `unknown` (nothing established — not an absence, not a
    completion). Unindexed uses are summaries; see `DemandOutcome`. -/
inductive WorkflowOutcome where
  | certifiedAbsence
  | witnessed
  | refused (r : RefusalKind)
  | unknown
  deriving DecidableEq, Repr

/-- An outcome *discharges* its demand when it carries a witness or a
    certified absence. `unknown` and refusals do not discharge. -/
def WorkflowOutcome.Discharged : WorkflowOutcome → Prop
  | .witnessed => True
  | .certifiedAbsence => True
  | .refused _ => False
  | .unknown => False

/-! ## Three composition semantics -/

/-- **Evidence aggregation.** Priority: refusal (first one wins), then
    witnessed, then unknown, then certified absence. Contract: `agg`
    answers "was anything refused, and otherwise does any witness
    exist?" It is a lossy aggregation: `agg witnessed unknown =
    witnessed` (proved below as a *counterexample* to using `agg` for
    obligations). `agg` must not be used to authorize completion of
    required obligations; use `obl`. -/
def WorkflowOutcome.agg : WorkflowOutcome → WorkflowOutcome → WorkflowOutcome
  | .refused r, _ => .refused r
  | _, .refused r => .refused r
  | .witnessed, _ => .witnessed
  | _, .witnessed => .witnessed
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | .certifiedAbsence, .certifiedAbsence => .certifiedAbsence

/-- **Required-obligation composition.** A composite obligation is
    discharged only if every component is. Priority: refusal (first
    one wins), then unknown (unresolved), then witnessed, then
    certified absence. `obl certifiedAbsence certifiedAbsence =
    certifiedAbsence`, and `obl` never promotes an unknown or a
    refusal into a discharged outcome (`obl_discharged`). -/
def WorkflowOutcome.obl : WorkflowOutcome → WorkflowOutcome → WorkflowOutcome
  | .refused r, _ => .refused r
  | _, .refused r => .refused r
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | .witnessed, _ => .witnessed
  | _, .witnessed => .witnessed
  | .certifiedAbsence, .certifiedAbsence => .certifiedAbsence

/-- **Sequential execution.** The later outcome counts only when the
    earlier step lets execution reach it: a refusal or an unknown on
    the left is the composite outcome (execution does not proceed past
    an unresolved or refused step); a discharged left step yields the
    right outcome unchanged. -/
def WorkflowOutcome.seqExec : WorkflowOutcome → WorkflowOutcome → WorkflowOutcome
  | .refused r, _ => .refused r
  | .unknown, _ => .unknown
  | .witnessed, b => b
  | .certifiedAbsence, b => b

theorem WorkflowOutcome.agg_refused_left (r : RefusalKind) (x : WorkflowOutcome) :
    WorkflowOutcome.agg (.refused r) x = .refused r := by
  cases x <;> rfl

theorem WorkflowOutcome.obl_refused_left (r : RefusalKind) (x : WorkflowOutcome) :
    WorkflowOutcome.obl (.refused r) x = .refused r := by
  cases x <;> rfl

/-- A refusal on the right propagates through `obl`, provided the left
    outcome is not itself a refusal (first refusal wins). -/
theorem WorkflowOutcome.obl_refused_right (x : WorkflowOutcome) (r : RefusalKind)
    (hx : ∀ r', x ≠ .refused r') :
    WorkflowOutcome.obl x (.refused r) = .refused r := by
  cases x with
  | certifiedAbsence => rfl
  | witnessed => rfl
  | unknown => rfl
  | refused r' => exact absurd rfl (hx r')

/-- `obl` never promotes: if the composite is discharged, both
    components were. This is the property the original single `seq`
    lacked for `unknown`. -/
theorem WorkflowOutcome.obl_discharged (a b : WorkflowOutcome)
    (h : (WorkflowOutcome.obl a b).Discharged) :
    a.Discharged ∧ b.Discharged := by
  cases a <;> cases b <;> simp_all [WorkflowOutcome.obl, WorkflowOutcome.Discharged]

/-- `obl` never promotes `unknown` to a certified absence, either side. -/
theorem WorkflowOutcome.obl_never_promotes_unknown_to_absence (x : WorkflowOutcome) :
    WorkflowOutcome.obl .unknown x ≠ .certifiedAbsence ∧
    WorkflowOutcome.obl x .unknown ≠ .certifiedAbsence := by
  cases x <;> simp [WorkflowOutcome.obl]

/-- Unit laws (digest item D1): `certifiedAbsence` is a two-sided
    unit for `obl`, and a left unit for `agg` and `seqExec`. It is
    *not* a right unit for `agg` in the presence of a witness — that
    asymmetry is the aggregation contract, stated not hidden. -/
theorem WorkflowOutcome.obl_unit_left (x : WorkflowOutcome) :
    WorkflowOutcome.obl .certifiedAbsence x = x := by
  cases x <;> rfl

theorem WorkflowOutcome.obl_unit_right (x : WorkflowOutcome) :
    WorkflowOutcome.obl x .certifiedAbsence = x := by
  cases x <;> rfl

theorem WorkflowOutcome.agg_unit_left (x : WorkflowOutcome) :
    WorkflowOutcome.agg .certifiedAbsence x = x := by
  cases x <;> rfl

theorem WorkflowOutcome.seqExec_unit_left (x : WorkflowOutcome) :
    WorkflowOutcome.seqExec .certifiedAbsence x = x :=
  rfl

theorem WorkflowOutcome.obl_assoc (a b c : WorkflowOutcome) :
    WorkflowOutcome.obl (WorkflowOutcome.obl a b) c =
    WorkflowOutcome.obl a (WorkflowOutcome.obl b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem WorkflowOutcome.agg_assoc (a b c : WorkflowOutcome) :
    WorkflowOutcome.agg (WorkflowOutcome.agg a b) c =
    WorkflowOutcome.agg a (WorkflowOutcome.agg b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem WorkflowOutcome.seqExec_assoc (a b c : WorkflowOutcome) :
    WorkflowOutcome.seqExec (WorkflowOutcome.seqExec a b) c =
    WorkflowOutcome.seqExec a (WorkflowOutcome.seqExec b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem WorkflowOutcome.seqExec_refused_left (r : RefusalKind) (x : WorkflowOutcome) :
    WorkflowOutcome.seqExec (.refused r) x = .refused r := by
  cases x <;> rfl

theorem WorkflowOutcome.seqExec_unknown_left (x : WorkflowOutcome) :
    WorkflowOutcome.seqExec .unknown x = .unknown :=
  rfl

theorem WorkflowOutcome.seqExec_of_discharged (a b : WorkflowOutcome)
    (h : a.Discharged) : WorkflowOutcome.seqExec a b = b := by
  cases a with
  | witnessed => rfl
  | certifiedAbsence => rfl
  | refused r => simp [WorkflowOutcome.Discharged] at h
  | unknown => simp [WorkflowOutcome.Discharged] at h

/-! ## Finite counterexamples (review item 4) -/

/-- Counterexample 1: a witnessed candidate with unknown verification.
    Aggregation reports `witnessed` (and thereby *loses* the unresolved
    verification); obligation composition and sequential execution both
    report `unknown`. This is the local-green / global-red shape. -/
theorem counterexample_witnessed_candidate_unknown_verification :
    WorkflowOutcome.agg .witnessed .unknown = .witnessed ∧
    WorkflowOutcome.obl .witnessed .unknown = .unknown ∧
    WorkflowOutcome.seqExec .witnessed .unknown = .unknown :=
  ⟨rfl, rfl, rfl⟩

/-- Counterexample 2 (demand-indexed form in §Demand below): two
    distinct refusals — the first wins under all three operations, so
    the second refusal's kind is *not* recoverable from the composite.
    Summaries are lossy in exactly this way. -/
theorem counterexample_two_refusals (r₁ r₂ : RefusalKind) :
    WorkflowOutcome.obl (.refused r₁) (.refused r₂) = .refused r₁ ∧
    WorkflowOutcome.agg (.refused r₁) (.refused r₂) = .refused r₁ :=
  ⟨rfl, rfl⟩

/-- Counterexample 3: locally successful steps with an unresolved
    global obligation — folding `obl` over the step list keeps the
    unresolved step visible. -/
theorem counterexample_local_success_global_unresolved :
    ([WorkflowOutcome.witnessed, .witnessed, .unknown].foldl
      WorkflowOutcome.obl .certifiedAbsence) = .unknown :=
  rfl

/-! ## Demand-indexed outcomes and lossy summaries -/

/-- Outcomes indexed by demand: each demand carries its own outcome.
    This is the non-lossy layer. (A plain function type is used
    deliberately: the estate's demand-indexed evidence in Aleph/CODA
    is richer, and this skeleton does not compete with it — it states
    the minimum structure the workflow review needs, namely that an
    outcome belongs to a demand.) -/
abbrev DemandOutcome (D : Type) := D → WorkflowOutcome

/-- The summary of a demand-indexed assignment over a stated list of
    demands, by folding required-obligation composition. The list is
    part of the statement: a summary over `[d]` says nothing about
    any demand not in the list. -/
def summarize (D : Type) (o : DemandOutcome D) (ds : List D) : WorkflowOutcome :=
  ds.foldl (fun acc d => WorkflowOutcome.obl acc (o d)) .certifiedAbsence

/-- A summary authorizes nothing about an omitted demand: there exist
    two assignments with the *same* summary over `[candidate]` whose
    outcomes for `verification` differ — one discharged, one unknown. -/
theorem summarize_omits_demand :
    ∃ (o₁ o₂ : DemandOutcome (Fin 2)),
      summarize (Fin 2) o₁ [0] = summarize (Fin 2) o₂ [0] ∧
      o₁ 1 = WorkflowOutcome.witnessed ∧ o₂ 1 = WorkflowOutcome.unknown := by
  refine ⟨fun _ => .witnessed, fun d => if d = 0 then .witnessed else .unknown,
    rfl, rfl, ?_⟩
  rfl

/-- Counterexample 2, demand-indexed: a witness for the candidate
    demand does not discharge an unknown verification demand. The
    two-demand summary is `unknown`, not `witnessed`. -/
theorem counterexample_two_demands :
    summarize (Fin 2)
      (fun d => if d = 0 then WorkflowOutcome.witnessed else .unknown)
      [0, 1] = WorkflowOutcome.unknown :=
  rfl

/-- If a two-demand summary *is* a certified absence, both demands
    were certified absent — absence is scoped to its demands. -/
theorem summarize_two_demands_absence (o : DemandOutcome (Fin 2))
    (h : summarize (Fin 2) o [0, 1] = WorkflowOutcome.certifiedAbsence) :
    o 0 = WorkflowOutcome.certifiedAbsence ∧
    o 1 = WorkflowOutcome.certifiedAbsence := by
  cases h0 : o 0 <;> cases h1 : o 1 <;>
    simp_all [summarize, WorkflowOutcome.obl]

/-! ## Guarded graft: a primitive, not a mutation-testing formalization -/

/-- Graft through a `PlanarGraftSystem` only when `guard` accepts the
    exact graft triple `(t, i, u)`; otherwise `none`. This is a
    **guarded composition primitive**. It formalizes nothing about
    mutation testing, guard necessity, or restoration; that evidence
    contract is `MutationKill` below. -/
def guardedGraft (S : PlanarGraftSystem) (guard : S.Tree → Nat → S.Tree → Bool)
    (t : S.Tree) (i : Nat) (u : S.Tree) : Option S.Tree :=
  if guard t i u then S.graft t i u else none

/-- A false guard makes the guarded graft fail closed. -/
theorem guardedGraft_none_of_guard_false (S : PlanarGraftSystem)
    (guard : S.Tree → Nat → S.Tree → Bool) (t : S.Tree) (i : Nat) (u : S.Tree)
    (h : guard t i u = false) :
    guardedGraft S guard t i u = none := by
  simp [guardedGraft, h]

/-- A successful guarded graft preserves the root output, by the graft
    system's own `output_graft` law. -/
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

/-- Guard conjunction (digest item D2): guarding by `g₁ && g₂` is
    guarding by `g₁` first and then by `g₂`. -/
theorem guardedGraft_and (S : PlanarGraftSystem)
    (g₁ g₂ : S.Tree → Nat → S.Tree → Bool) (t : S.Tree) (i : Nat) (u : S.Tree) :
    guardedGraft S (fun t i u => g₁ t i u && g₂ t i u) t i u =
      if g₁ t i u then guardedGraft S g₂ t i u else none := by
  cases hg₁ : g₁ t i u <;> simp [guardedGraft, hg₁]

/-- The guarded graft, instantiated on the Moscow planar graft system.
    The guard is a parameter: this definition fixes no guard policy. -/
def moscowGuardedGraft (guard : moscowPlanarGraftSystem.Tree → Nat →
    moscowPlanarGraftSystem.Tree → Bool) :
    moscowPlanarGraftSystem.Tree → Nat → moscowPlanarGraftSystem.Tree →
    Option moscowPlanarGraftSystem.Tree :=
  guardedGraft moscowPlanarGraftSystem guard

/-! ## Mutation-kill evidence contract (digest item D3) -/

/-- A recorded mutation kill, as an evidence contract over a suite
    `Suite` (a decidable pass/fail on programs of type `α → Bool`):
    the suite passes the original, fails the mutated program, passes
    the restored program, and the restored program *is* the original.
    This is the Lean shape of the Track B mutation records.

    What it establishes: sensitivity of this one suite to this one
    mutation. What it does not establish: that the original program is
    correct, that the guard the mutation removed is necessary in
    general, or that any other mutation is detected. -/
structure MutationKill {α : Type} (Suite : (α → Bool) → Bool)
    (original mutated restored : α → Bool) : Prop where
  baseline_pass : Suite original = true
  mutation_fail : Suite mutated = false
  restored_pass : Suite restored = true
  restoration_eq : restored = original

/-- A mutation kill separates the original from the mutant under the
    suite: the suite's verdicts on them differ. -/
theorem MutationKill.sensitive {α : Type} {Suite : (α → Bool) → Bool}
    {original mutated restored : α → Bool}
    (k : MutationKill Suite original mutated restored) :
    Suite original ≠ Suite mutated := by
  rw [k.baseline_pass, k.mutation_fail]; decide

/-- A finite instance: the suite "guard refuses 0 and accepts 3" kills
    the mutation that removes the guard (accept everything), with
    restoration. A check on two named inputs — sensitivity on those
    inputs only. -/
def guardSuite (g : Nat → Bool) : Bool :=
  (!g 0) && g 3

theorem mutationKill_guard_removed :
    MutationKill guardSuite (fun n => 0 < n) (fun _ => true) (fun n => 0 < n) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Host-check contract, as a finite model (digest item D4) -/

/-- The *shape* of a host check, modelled finitely: a checker for
    trace/determinant claims on 2×2 integer matrices. Acceptance is
    *defined* as the two exact equalities, so acceptance implies the
    claimed equalities by construction (`hostCheck_sound`). This
    models the contract a real host checker (e.g. the Track A charpoly
    checker) is held to; it does not establish anything about that
    checker's implementation, which has no Lean owner here. -/
def hostCheck2x2 (a b c d trace det : Int) : Bool :=
  decide (a + d = trace ∧ a * d - b * c = det)

theorem hostCheck_sound (a b c d trace det : Int)
    (h : hostCheck2x2 a b c d trace det = true) :
    a + d = trace ∧ a * d - b * c = det := by
  simpa [hostCheck2x2] using h

/-- Negative control: a wrong determinant claim is refused. -/
theorem hostCheck_refuses_wrong_det :
    hostCheck2x2 1 0 0 1 2 2 = false :=
  rfl

/-! ## Receipt binding shape (digest item D5) -/

/-- A toy digest (a stand-in, *not* SHA-256): the binding *shape* is
    what is formalized here — a receipt binds a payload exactly when
    its recorded digest equals the digest recomputed from the
    payload. Real custody uses SHA-256 over bytes, as in the Track A
    `run.sha256` records; no Lean owner for SHA-256 is claimed. -/
def toyDigest (payload : List Nat) : Nat :=
  payload.foldl (fun acc n => acc * 31 + n + 1) 0

/-- A receipt (a status plus a recorded digest) binds a payload when
    the recorded digest recomputes. Binding is about the payload's
    identity, not about the status's correctness: a receipt can bind
    a payload whose status is a refusal. -/
structure ReceiptBinding (payload : List Nat) (status : WorkflowOutcome)
    (recordedDigest : Nat) : Prop where
  binds : recordedDigest = toyDigest payload

theorem receiptBinding_of_recompute (payload : List Nat) (status : WorkflowOutcome) :
    ReceiptBinding payload status (toyDigest payload) :=
  ⟨rfl⟩

/-- A mismatched digest does not bind, whatever the status says. -/
theorem no_binding_of_digest_mismatch (payload : List Nat)
    (status : WorkflowOutcome) (d : Nat) (h : d ≠ toyDigest payload) :
    ¬ ReceiptBinding payload status d :=
  fun hb => h hb.binds

/-! ## Planning-DAG instance, finite example (digest item D6) -/

/-- A three-stage planning pipeline (plan, execute, verify) as a
    demand-indexed assignment over `Fin 3`, summarized by `obl`. When
    verification is unknown, the pipeline summary is unknown however
    the earlier stages went — the D6 instance of the two-demands
    counterexample, on the planning shape of `typed_planning_v1`. -/
theorem planning_pipeline_unresolved_verification :
    summarize (Fin 3)
      (fun d => if d = 2 then WorkflowOutcome.unknown else .witnessed)
      [0, 1, 2] = WorkflowOutcome.unknown :=
  rfl

/-- Deterministic replay: the same assignment summarized over the
    same demand list gives the same summary. (The `typed_planning_v1`
    deterministic arm is a recorded instance of this shape; the
    theorem itself is just function determinism, stated so the
    contract is explicit.) -/
theorem summarize_deterministic (D : Type) (o : DemandOutcome D) (ds : List D) :
    summarize D o ds = summarize D o ds :=
  rfl

/-! ## Key-uniqueness finite check (digest item D7) -/

/-- The key-uniqueness guard shape behind `nested_colour_key_equality`
    and the duplicate-declaration controls: a key list is accepted
    exactly when it has no duplicates. -/
def keysUnique (keys : List String) : Bool :=
  decide keys.Nodup

theorem keysUnique_accepts_distinct :
    keysUnique ["colour", "arity", "output"] = true :=
  rfl

/-- Negative control: a duplicated key is refused. -/
theorem keysUnique_refuses_duplicate :
    keysUnique ["colour", "arity", "colour"] = false :=
  rfl

theorem keysUnique_iff (keys : List String) :
    keysUnique keys = true ↔ keys.Nodup := by
  simp [keysUnique]

end Ana054Operads
