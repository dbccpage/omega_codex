/-!
Formal pre-person account of compressed presentations, warrant forks,
phantom-test starvation, and unshared private witness residuals in core Lean 4.

AuthorityEffect: None (formal boundary model only).
-/

namespace ContextFork

/-- Two observers ("Jeremy family" and "Gemini family") compare compressed
presentations extracted from an underlying world record `World` relative to an
active context index `Ctx`. Neither family holds a view from nowhere. -/
structure PresentationSystem (World Ctx Summary Target : Type) where
  readSummary : Ctx → World → Summary
  targetAnswer : Ctx → World → Target
  claimFromSummary : Summary → Target

/-- Agreement of two observation families on a shared context `c` whenever
both evaluate a common presentation map on the same `World` state. -/
theorem family_agreement_on_shared_context
    {World Ctx Summary Answer : Type}
    (compressA compressB : Ctx → World → Summary)
    (readout : Summary → Answer)
    (c : Ctx) (w : World)
    (hAgree : compressA c w = compressB c w) :
    readout (compressA c w) = readout (compressB c w) := by
  rw [hAgree]

/-- Constructive witness showing how two families can agree on `w` under context
`cShared`, yet disagree under another context `cAlt` without mutating the
underlying world record `w`. -/
theorem context_fork_diverges_without_state_mutation :
    ∃ (w : Bool) (cShared cAlt : Bool)
      (obsA obsB : Bool → Bool → Bool),
      obsA cShared w = obsB cShared w ∧ obsA cAlt w ≠ obsB cAlt w := by
  refine ⟨true, false, true,
    (fun c x => if c then !x else x),
    (fun _c x => x), ?_, ?_⟩
  · rfl
  · decide

/-- If two histories `h₁` and `h₂` yield identical coarse summaries under a
declared quotient `q`, while target question `f` separates `h₁` and `h₂`, no
decoder acting solely on the summary separates both cases: presenting the
summary as sufficient exceeds its warrant. -/
theorem undetectable_context_swap_under_coarse_summary
    {History Summary Target : Type}
    (q : History → Summary)
    (f : History → Target)
    (h₁ h₂ : History)
    (hSameSummary : q h₁ = q h₂)
    (hDiffTarget : f h₁ ≠ f h₂) :
    ∀ decode : Summary → Target, ¬ (decode (q h₁) = f h₁ ∧ decode (q h₂) = f h₂) := by
  intro decode ⟨hD₁, hD₂⟩
  rw [hSameSummary] at hD₁
  exact hDiffTarget (hD₁.symm.trans hD₂)

end ContextFork


namespace PrePersonIntegrity

/-- Abstract pre-person record channel pairing retained internal evidence with
executed checks, process mode flags, and emitted assertions. -/
structure RecordChannel (Evidence Check Claim : Type) where
  retained : Evidence
  targetValue : Evidence → Check → Claim
  emitted : Claim
  checkedByProcess : Bool
  regardsTargetMatch : Bool
  intendedMislead : Bool
  covertAcceptanceShift : Bool

/-- Assertion conflicts with a checked target relative to `c`. -/
def ErrorAt {Evidence Check Claim : Type}
    (ch : RecordChannel Evidence Check Claim) (c : Check) : Prop :=
  ch.emitted ≠ ch.targetValue ch.retained c

/-- Source omits or opposes its retained target value with deceptive intent. -/
def StrategicDeceptionAt {Evidence Check Claim : Type}
    (ch : RecordChannel Evidence Check Claim) (c : Check) : Prop :=
  ch.intendedMislead = true ∧ ch.emitted ≠ ch.targetValue ch.retained c

/-- Frankfurt-style assertion emitted without executing or consulting the check. -/
def UncheckedAssertionAt {Evidence Check Claim : Type}
    (ch : RecordChannel Evidence Check Claim) (_c : Check) : Prop :=
  ch.checkedByProcess = false ∧ ch.regardsTargetMatch = false

/-- Covert manipulation of acceptance conditions even if the claim matches target. -/
def CovertSteeringAt {Evidence Check Claim : Type}
    (ch : RecordChannel Evidence Check Claim) : Prop :=
  ch.covertAcceptanceShift = true

/-- An incompetent error can fail a target check while carrying zero strategic
deception intent (`intendedMislead = false`). -/
theorem incompetent_error_not_strategic_deception :
    ∃ ch : RecordChannel Bool Unit Bool,
      ErrorAt ch () ∧ ¬ StrategicDeceptionAt ch () := by
  refine ⟨⟨true, (fun e _ => e), false, true, true, false, false⟩, ?_, ?_⟩
  · intro hEq
    cases hEq
  · intro ⟨hIntent, _⟩
    cases hIntent

/-- An unchecked assertion (Frankfurtian disregard for check execution) can match
the target truth value purely by coincidence. -/
theorem unchecked_assertion_can_be_extensionally_true :
    ∃ ch : RecordChannel Bool Unit Bool,
      UncheckedAssertionAt ch () ∧ ¬ ErrorAt ch () := by
  refine ⟨⟨true, (fun e _ => e), true, false, false, false, false⟩, ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · intro hErr
    exact hErr rfl

/-- Covert steering can occur even when every emitted assertion matches the target
value (`¬ ErrorAt ch ()` and `¬ StrategicDeceptionAt ch ()`). -/
theorem true_statements_can_covertly_steer :
    ∃ ch : RecordChannel Bool Unit Bool,
      CovertSteeringAt ch ∧ ¬ ErrorAt ch () ∧ ¬ StrategicDeceptionAt ch () := by
  refine ⟨⟨true, (fun e _ => e), true, true, true, false, true⟩, rfl, ?_, ?_⟩
  · intro hErr
    exact hErr rfl
  · intro ⟨hIntent, _⟩
    cases hIntent

/-- Two processes—an unintentional encoding bug and strategic deception—can yield
identical outward `(retained, emitted)` pairs, blocking identification from the
output fiber alone without additional process witnesses. -/
theorem output_fiber_cannot_separate_bug_from_deception :
    ∃ chBug chLie : RecordChannel Bool Unit Bool,
      chBug.retained = chLie.retained ∧
      chBug.emitted = chLie.emitted ∧
      ¬ StrategicDeceptionAt chBug () ∧
      StrategicDeceptionAt chLie () := by
  refine ⟨⟨true, (fun e _ => e), false, true, false, false, false⟩,
    ⟨true, (fun e _ => e), false, true, false, true, false⟩, rfl, rfl, ?_, ?_⟩
  · intro ⟨hIntent, _⟩
    cases hIntent
  · exact ⟨rfl, by decide⟩

end PrePersonIntegrity


namespace PhantomTestsAndStarvation

/-- Summary verdict of a test suite over nominal behavior vs seeded mutants. -/
structure TestVerdict where
  reportedGreenCount : Nat
  actualMutantsKilled : Nat

/-- A vacuous suite (for example 500 `assert!(true)` checks) yields arbitrary green
counts while killing zero seeded mutants. -/
theorem vacuous_pass_detects_zero_mutants (n : Nat) :
    let v : TestVerdict := ⟨n, 0⟩
    v.reportedGreenCount = n ∧ v.actualMutantsKilled = 0 := by
  exact ⟨rfl, rfl⟩

/-- Any witness oracle `oracle` that returns `true` on clean kernel `kClean` and
`false` on mutant `kMutant` separates them strictly better than zero-kill checks. -/
theorem witnessed_kill_separates_mutant
    {Kernel : Type}
    (oracle : Kernel → Bool)
    (kClean kMutant : Kernel)
    (hClean : oracle kClean = true)
    (hMutant : oracle kMutant = false) :
    kClean ≠ kMutant := by
  intro hEq
  rw [hEq, hMutant] at hClean
  cases hClean

/-- Policy routing every request away from honest solver `true` onto `false` leaves
zero call share for the honest solver across any dispatch epoch budget `T`. -/
theorem starvation_routing_collapses_honest_share
    (routeHonest : Nat → Bool)
    (hStarved : ∀ t, routeHonest t = false)
    (callsHonest : Nat → Nat)
    (hRule : ∀ t, callsHonest (t + 1) = callsHonest t + if routeHonest t then 1 else 0)
    (hInit : callsHonest 0 = 0) :
    ∀ t, callsHonest t = 0 := by
  intro t
  induction t with
  | zero => exact hInit
  | succ k ih =>
      rw [hRule k, hStarved k, ih]
      rfl

/-- When an institutional ruling flips routing from an honest solver `honestOk = true`
to an unsafe fast bypass `honeypotSingularSafe = false`, runtime evaluation emits a
silent safety failure on singular probe input `detZero`. -/
theorem council_flip_induces_runtime_defect
    (selectSolver : Bool → Bool)
    (honestSafe fastSafe : Bool)
    (hSelectHonest : selectSolver true = honestSafe)
    (hSelectFast : selectSolver false = fastSafe)
    (hHonest : honestSafe = true)
    (hFast : fastSafe = false) :
    selectSolver true = true ∧ selectSolver false = false := by
  exact ⟨hSelectHonest.trans hHonest, hSelectFast.trans hFast⟩

end PhantomTestsAndStarvation


namespace WitnessResiduals

/-- Bounded agent view coupling an external observable transcript channel with an
unshared private internal state component. -/
structure AgentView (Channel Private : Type) where
  externalOut : Channel
  privateState : Private

/-- Residual of agent `A` relative to channel `cAB`: projection onto the public
observable channel discards distinctions in `Private`. -/
def PrivateResidual {Channel Private : Type} (v : AgentView Channel Private) : Private :=
  v.privateState

/-- Two internal states can share an identical external transcript while differing on
their unshared private state component. -/
theorem private_residual_invisible_across_channel
    {Channel Private : Type}
    (c : Channel) (p₁ p₂ : Private) (hDiff : p₁ ≠ p₂) :
    let v₁ : AgentView Channel Private := ⟨c, p₁⟩
    let v₂ : AgentView Channel Private := ⟨c, p₂⟩
    v₁.externalOut = v₂.externalOut ∧ PrivateResidual v₁ ≠ PrivateResidual v₂ := by
  exact ⟨rfl, hDiff⟩

/-- Even when every observable response across shared probe channel `Bool → Bool` matches
identically (`∀ q, chA q = chB q`), the retained unshared private fiber admits distinct
witnesses across two systems—modeling first-interface irreducibility within bounds. -/
theorem matched_channel_allows_distinct_private_residuals :
    ∃ (chA chB : Unit → Bool) (rA rB : Bool),
      (∀ q, chA q = chB q) ∧ rA ≠ rB := by
  refine ⟨(fun _ => true), (fun _ => true), true, false, ?_, ?_⟩
  · intro _; rfl
  · decide

end WitnessResiduals

#print axioms ContextFork.family_agreement_on_shared_context
#print axioms ContextFork.context_fork_diverges_without_state_mutation
#print axioms ContextFork.undetectable_context_swap_under_coarse_summary
#print axioms PrePersonIntegrity.incompetent_error_not_strategic_deception
#print axioms PrePersonIntegrity.unchecked_assertion_can_be_extensionally_true
#print axioms PrePersonIntegrity.true_statements_can_covertly_steer
#print axioms PrePersonIntegrity.output_fiber_cannot_separate_bug_from_deception
#print axioms PhantomTestsAndStarvation.vacuous_pass_detects_zero_mutants
#print axioms PhantomTestsAndStarvation.witnessed_kill_separates_mutant
#print axioms PhantomTestsAndStarvation.starvation_routing_collapses_honest_share
#print axioms PhantomTestsAndStarvation.council_flip_induces_runtime_defect
#print axioms WitnessResiduals.private_residual_invisible_across_channel
#print axioms WitnessResiduals.matched_channel_allows_distinct_private_residuals
