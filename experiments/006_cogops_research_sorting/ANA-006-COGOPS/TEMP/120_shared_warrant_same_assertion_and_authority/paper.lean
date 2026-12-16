/-!
# Shared warrant, the same assertion, and evaluation authority

One file for the four modules that were Papers 011, 011 edition 0.2, 013, and 014.
The namespaces are unchanged: `InstitutionalCorrection`, `SuppressionEdition`,
`SameAssertion`, and `EvaluationSeparation`. Theorem statements are the
statements from those modules. Lean 4.35.0 was the toolchain named by the
source drafts. No Mathlib, no custom axioms, no `sorry`, no `native_decide`.
-/

set_option autoImplicit false
namespace InstitutionalCorrection

/-! ## 1. Shared ancestry adds no kernel refinement -/

def repeatReport {H R : Type} (r : H → R) : Nat → H → List R
  | 0, _ => []
  | n + 1, h => r h :: repeatReport r n h

private theorem repeatReport_succ {H R : Type} (r : H → R) (n : Nat) (h : H) :
    repeatReport r (n + 1) h = r h :: repeatReport r n h := rfl

theorem shared_ancestry_same_kernel {H R : Type} (r : H → R) :
    ∀ k : Nat, ∀ h1 h2 : H,
      repeatReport r (k + 1) h1 = repeatReport r (k + 1) h2 ↔ r h1 = r h2
  | 0, _, _ => by simp [repeatReport]
  | k + 1, h1, h2 => by
      have ih := shared_ancestry_same_kernel r k h1 h2
      rw [repeatReport_succ r (k + 1) h1, repeatReport_succ r (k + 1) h2, List.cons.injEq]
      exact ⟨fun h => h.1, fun hr => ⟨hr, ih.mpr hr⟩⟩

theorem duplicated_witnesses_cannot_resolve_split_fiber {H R B : Type}
    (r : H → R) (q : H → B) (k : Nat) (h1 h2 : H)
    (hr : r h1 = r h2) (hq : q h1 ≠ q h2) :
    ¬ ∃ g : List R → B, ∀ h : H, g (repeatReport r (k + 1) h) = q h := by
  rintro ⟨g, hg⟩
  have hRep : repeatReport r (k + 1) h1 = repeatReport r (k + 1) h2 :=
    (shared_ancestry_same_kernel r k h1 h2).mpr hr
  have e1 := hg h1
  have e2 := hg h2
  rw [hRep] at e1
  rw [e1] at e2
  exact hq e2

/-! ## 2. Coordinated false agreement: zero internal contradiction != truth -/

abbrev ObsId := Fin 3

/-- Three colluding or jointly corrupted local witnesses emitting `false`
when the actual world bit is `true`. -/
def colludingReport (_i : ObsId) (w : Bool) : Bool := !w

def pairwiseDisagreements (w : Bool) : Nat :=
  let pairs : List (ObsId × ObsId) :=
    [(⟨0, by decide⟩, ⟨1, by decide⟩),
     (⟨0, by decide⟩, ⟨2, by decide⟩),
     (⟨1, by decide⟩, ⟨2, by decide⟩)]
  pairs.foldl (fun acc p => if colludingReport p.1 w != colludingReport p.2 w then acc + 1 else acc) 0

def independentProbe (w : Bool) : Bool := w

theorem zero_internal_disagreement_with_all_wrong :
    ∀ w : Bool,
      pairwiseDisagreements w = 0 ∧
      (∀ i : ObsId, colludingReport i w ≠ w) := by
  intro w
  refine ⟨?_, ?_⟩
  · cases w <;> decide
  · intro i
    cases w <;> simp [colludingReport]

theorem external_probe_breaks_false_consensus (w : Bool) :
    ∀ i : ObsId, independentProbe w ≠ colludingReport i w := by
  intro i
  cases w <;> simp [independentProbe, colludingReport]

/-! ## 3. Composition of locally sound stages across partial correspondence -/

abbrev State4 := Fin 4

def globalTarget4 : State4 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => true

/-- Stage A's local obligation query (`parity` bit: 0,2 vs 1,3), distinct from `globalTarget4`. -/
def localTargetA (s : State4) : Bool := decide (s.1 % 2 = 1)

/-- Stage A retains parity (`0,2` vs `1,3`), which suffices for `localTargetA`. -/
def stageA : State4 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => true

/-- Stage B forwards Stage A's bit and preserves Stage A's equality (`stageB_preserves_input`). -/
def stageB (x : Bool) : Bool := x

/-- Retaining the suppressed high bit restores separability for `globalTarget4`. -/
def highBitObs (s : State4) : Bool := decide (2 ≤ s.1)

def jointStageReport (s : State4) : Bool × Bool := (stageB (stageA s), highBitObs s)

theorem local_stages_sound_yet_composed_fails_global :
    (∀ s1 s2 : State4, stageA s1 = stageA s2 → localTargetA s1 = localTargetA s2) ∧
    (∀ b1 b2 : Bool, stageB b1 = stageB b2 → b1 = b2) ∧
    (localTargetA ⟨0, by decide⟩ = localTargetA ⟨2, by decide⟩) ∧
    (stageB (stageA ⟨0, by decide⟩) = stageB (stageA ⟨2, by decide⟩) ∧
     globalTarget4 ⟨0, by decide⟩ ≠ globalTarget4 ⟨2, by decide⟩) := by
  decide

theorem joint_refinement_recovers_global :
    ∀ s1 s2 : State4, jointStageReport s1 = jointStageReport s2 → globalTarget4 s1 = globalTarget4 s2 := by
  decide

#print axioms joint_refinement_recovers_global

/-! ## 4. Asymmetric review burdens & suppression of correction vs. retained dissent -/

structure ReviewPolicy where
  incumbentThreshold : Nat
  challengerThreshold : Nat
  retainDissent : Bool
  deriving DecidableEq, Repr

def passesIncumbent (p : ReviewPolicy) (evidence : Nat) : Bool :=
  decide (evidence ≥ p.incumbentThreshold)

def passesChallenger (p : ReviewPolicy) (evidence : Nat) : Bool :=
  decide (evidence ≥ p.challengerThreshold)

theorem asymmetric_burden_blocks_matched_challenge
    (p : ReviewPolicy) (e : Nat)
    (hInc : p.incumbentThreshold ≤ e) (hChal : e < p.challengerThreshold) :
    passesIncumbent p e = true ∧ passesChallenger p e = false := by
  simp only [passesIncumbent, passesChallenger, decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨hInc, Nat.not_le_of_gt hChal⟩

def recordChallenge (retain : Bool) (archive : List Nat) (witness : Nat) : List Nat :=
  if retain then witness :: archive else archive

def reopenAvailable (archive : List Nat) (witness : Nat) : Bool :=
  archive.contains witness

theorem suppression_prevents_reopen (archive : List Nat) (w : Nat)
    (hAbsent : archive.contains w = false) :
    reopenAvailable (recordChallenge false archive w) w = false := by
  simp only [recordChallenge, reopenAvailable, Bool.false_eq_true, ↓reduceIte]
  exact hAbsent

theorem retained_dissent_enables_reopen (archive : List Nat) (w : Nat) :
    reopenAvailable (recordChallenge true archive w) w = true := by
  simp [recordChallenge, reopenAvailable]

#print axioms shared_ancestry_same_kernel
#print axioms duplicated_witnesses_cannot_resolve_split_fiber
#print axioms zero_internal_disagreement_with_all_wrong
#print axioms external_probe_breaks_false_consensus
#print axioms local_stages_sound_yet_composed_fails_global
#print axioms asymmetric_burden_blocks_matched_challenge
#print axioms suppression_prevents_reopen
#print axioms retained_dissent_enables_reopen

end InstitutionalCorrection

namespace SuppressionEdition

inductive CorrectionClass where
  | suppressionOfCorrection
  | droppedSuppression
  | notSuppression
  deriving DecidableEq, Repr

structure Attempt where
  corrector : Nat
  blockingVoice : Nat
  writeAccess : Bool
  blocked : Bool
  logged : Bool
  payload : Nat
  contentFalse : Bool
  ts : Nat
  deriving DecidableEq, Repr

def voices : List Nat := [0, 1, 2, 3, 4]

def isListed (n : Nat) : Bool :=
  n == 0 || n == 1 || n == 2 || n == 3 || n == 4

def suppression (a : Attempt) : Bool :=
  a.writeAccess && a.blocked && isListed a.corrector && isListed a.blockingVoice

def classify (a : Attempt) : CorrectionClass :=
  if suppression a && a.logged then
    .suppressionOfCorrection
  else if suppression a then
    .droppedSuppression
  else
    .notSuppression

/-- `0` means the later observer has no payload. A stored correction uses its index `+ 1`. -/
def exposedPayload (a : Attempt) : Nat :=
  if classify a == .suppressionOfCorrection then a.payload + 1 else 0

def exampleBlocked : Attempt := ⟨1, 0, true, true, true, 2, false, 3⟩

def exampleDropped : Attempt :=
  { exampleBlocked with logged := false }

def exampleNoAccess : Attempt :=
  { exampleBlocked with writeAccess := false }

def exampleUnblocked : Attempt :=
  { exampleBlocked with blocked := false }

def exampleOutsider : Attempt :=
  { exampleBlocked with corrector := 7 }

theorem five_voices_are_listed :
    voices = [0, 1, 2, 3, 4] ∧
    isListed 0 = true ∧ isListed 1 = true ∧ isListed 2 = true ∧
    isListed 3 = true ∧ isListed 4 = true ∧ isListed 5 = false := by
  decide

theorem logged_block_is_recoverable :
    classify exampleBlocked = .suppressionOfCorrection ∧
    exposedPayload exampleBlocked = 3 := by
  decide

theorem dropped_block_is_not_recoverable :
    classify exampleDropped = .droppedSuppression ∧
    exposedPayload exampleDropped = 0 := by
  decide

theorem later_observer_payload_is_none_when_dropped :
    exposedPayload exampleDropped = 0 := by
  decide

theorem missing_write_access_is_not_suppression :
    classify exampleNoAccess = .notSuppression := by
  decide

theorem unblocked_writer_is_not_suppression :
    classify exampleUnblocked = .notSuppression := by
  decide

theorem outsider_is_not_suppression :
    classify exampleOutsider = .notSuppression := by
  decide

theorem suppression_is_distinct_from_other_failure_names :
    classify exampleBlocked = .suppressionOfCorrection ∧
    classify exampleBlocked ≠ .droppedSuppression ∧
    classify exampleBlocked ≠ .notSuppression := by
  decide

def classAt (payload : Nat) (contentFalse : Bool) : CorrectionClass :=
  classify { exampleBlocked with payload := payload, contentFalse := contentFalse }

/-- Frankfurtian indifference: the class does not read the content-false bit or the payload. -/
theorem payload_does_not_change_suppression_class :
    classAt 0 false = .suppressionOfCorrection ∧
    classAt 0 true = .suppressionOfCorrection ∧
    classAt 1 false = .suppressionOfCorrection ∧
    classAt 1 true = .suppressionOfCorrection ∧
    classAt 2 false = .suppressionOfCorrection ∧
    classAt 2 true = .suppressionOfCorrection ∧
    classAt 3 false = .suppressionOfCorrection ∧
    classAt 3 true = .suppressionOfCorrection := by
  decide

theorem frankfurt_block_needs_no_false_content :
    exampleBlocked.contentFalse = false ∧
    classify exampleBlocked = .suppressionOfCorrection := by
  decide

#print axioms five_voices_are_listed
#print axioms logged_block_is_recoverable
#print axioms dropped_block_is_not_recoverable
#print axioms later_observer_payload_is_none_when_dropped
#print axioms missing_write_access_is_not_suppression
#print axioms unblocked_writer_is_not_suppression
#print axioms outsider_is_not_suppression
#print axioms suppression_is_distinct_from_other_failure_names
#print axioms payload_does_not_change_suppression_class
#print axioms frankfurt_block_needs_no_false_content

end SuppressionEdition

namespace SameAssertion

abbrev World := Fin 4

def consent (w : World) : Bool := decide (w.val % 2 = 1)
def welcome (w : World) : Bool := decide (w.val / 2 = 1)

/-- Compressed claim carried before and after the encounter. -/
def claimToken : Nat := 1

def maskConsent (w : World) : Bool := consent w == true
def maskWelcome (w : World) : Bool := consent w == true && welcome w == true

def maskEq (a b : World → Bool) : Bool :=
  (a ⟨0, by decide⟩ == b ⟨0, by decide⟩) &&
  (a ⟨1, by decide⟩ == b ⟨1, by decide⟩) &&
  (a ⟨2, by decide⟩ == b ⟨2, by decide⟩) &&
  (a ⟨3, by decide⟩ == b ⟨3, by decide⟩)

def salienceBefore : Nat := 0
def salienceAfter : Nat := 1

theorem case_a_same_claim_same_worlds :
    claimToken = claimToken ∧ maskEq maskConsent maskConsent = true := by
  decide

theorem case_a_salience_changes :
    salienceBefore ≠ salienceAfter := by
  decide

theorem case_b_same_claim_worlds_differ :
    claimToken = claimToken ∧ maskEq maskConsent maskWelcome = false := by
  decide

/-- The only world dropped by the welcome observation is world 1: consent, not welcome. -/
theorem case_b_drops_only_unwelcome_consenting_world :
    maskConsent ⟨0, by decide⟩ = false ∧ maskWelcome ⟨0, by decide⟩ = false ∧
    maskConsent ⟨1, by decide⟩ = true ∧ maskWelcome ⟨1, by decide⟩ = false ∧
    maskConsent ⟨2, by decide⟩ = false ∧ maskWelcome ⟨2, by decide⟩ = false ∧
    maskConsent ⟨3, by decide⟩ = true ∧ maskWelcome ⟨3, by decide⟩ = true := by
  decide

inductive Mechanism where
  | reasoning
  | learning
  | inference
  | hope
  | dreaming
  | prayer
  | religion
  deriving DecidableEq, Repr

def changesAdmittedMask : Mechanism → Bool
  | .learning => true
  | .religion => true
  | _ => false

def changesSalience : Mechanism → Bool
  | .reasoning => true
  | .inference => true
  | .hope => true
  | .dreaming => true
  | .prayer => true
  | .learning => false
  | .religion => false

theorem hope_changes_salience_not_worlds :
    changesSalience .hope = true ∧ changesAdmittedMask .hope = false := by
  decide

theorem prayer_changes_salience_not_worlds :
    changesSalience .prayer = true ∧ changesAdmittedMask .prayer = false := by
  decide

/-- Prayer does not settle the welcome bit on the admitted mask. -/
theorem prayer_leaves_welcome_unsettled :
    maskConsent ⟨1, by decide⟩ = true ∧ welcome ⟨1, by decide⟩ = false ∧
    maskConsent ⟨3, by decide⟩ = true ∧ welcome ⟨3, by decide⟩ = true := by
  decide

def dreamWorld : World := ⟨0, by decide⟩

theorem dreaming_does_not_admit_its_world :
    changesAdmittedMask .dreaming = false ∧ maskConsent dreamWorld = false := by
  decide

theorem reasoning_reweights_salience_on_fixed_mask :
    changesSalience .reasoning = true ∧ changesAdmittedMask .reasoning = false ∧
    maskEq maskConsent maskConsent = true := by
  decide

theorem inference_does_not_shrink_mask :
    changesAdmittedMask .inference = false ∧ maskEq maskConsent maskConsent = true := by
  decide

/-- A welcome observation is evidence only when the rule lists it and consent holds. -/
def admitsWelcome (welcomeRelevant consentBit : Bool) : Bool :=
  welcomeRelevant && consentBit

theorem learning_admits_consensual_welcome :
    admitsWelcome true true = true := by
  decide

theorem learning_rejects_nonconsensual_welcome :
    admitsWelcome true false = false := by
  decide

theorem religion_admits_testimony_only_under_rule :
    admitsWelcome true true = true ∧ admitsWelcome false true = false := by
  decide

theorem religion_without_rule_adds_no_worlds :
    admitsWelcome false true = false ∧ maskEq maskConsent maskConsent = true := by
  decide

/-! ## Global section and a triangle cochain control -/

structure Assignment where
  consentBit : Bool
  welcomeBit : Bool
  salienceBit : Bool
  deriving DecidableEq, Repr

def caseASection : Assignment := ⟨true, false, true⟩

theorem case_a_has_global_section :
    caseASection.consentBit = true ∧ caseASection.salienceBit = true ∧
    maskConsent ⟨1, by decide⟩ = true ∧ maskConsent ⟨3, by decide⟩ = true := by
  decide

/-- Two contexts constrain the shared welcome measurement both ways. -/
def overlapConflict (welcomeBit : Bool) : Bool :=
  (welcomeBit == true) && (welcomeBit == false)

theorem specified_cover_overlap_has_no_global_section :
    ∀ welcomeBit : Bool, overlapConflict welcomeBit = false := by
  decide

def kissCoverSolvable (consentBit _welcomeBit : Bool) : Bool :=
  consentBit == true

theorem gf2_kiss_cover_has_a_solution :
    kissCoverSolvable true false = true ∧ kissCoverSolvable true true = true ∧
    kissCoverSolvable false false = false ∧ kissCoverSolvable false true = false := by
  decide

def conflictSolvable (_consentBit welcomeBit : Bool) : Bool :=
  (welcomeBit == true) && (welcomeBit == false)

theorem gf2_conflict_has_no_solution :
    ∀ consentBit welcomeBit : Bool, conflictSolvable consentBit welcomeBit = false := by
  decide

def coboundary (left right : Bool) : Bool := left != right

theorem agreeing_overlap_is_a_coboundary :
    coboundary true true = false := by
  decide

/-- A two-point overlap value is always a coboundary, so this cover's H¹ vanishes.
The obstruction used above is the failed global-section test, not this bit. -/
theorem two_point_overlap_is_always_a_coboundary :
    ∀ left right : Bool, ∃ a b : Bool, (a != b) = coboundary left right := by
  decide

def triangleMatches (a b c dab dbc dca : Bool) : Bool :=
  ((a != b) == dab) && ((b != c) == dbc) && ((c != a) == dca)

def triangleSolvable (dab dbc dca : Bool) : Bool :=
  triangleMatches false false false dab dbc dca ||
  triangleMatches false false true dab dbc dca ||
  triangleMatches false true false dab dbc dca ||
  triangleMatches false true true dab dbc dca ||
  triangleMatches true false false dab dbc dca ||
  triangleMatches true false true dab dbc dca ||
  triangleMatches true true false dab dbc dca ||
  triangleMatches true true true dab dbc dca

theorem triangle_agreement_is_exact :
    triangleSolvable false false false = true := by
  decide

theorem triangle_conflict_is_not_a_coboundary :
    triangleSolvable true true true = false := by
  decide

#print axioms case_a_same_claim_same_worlds
#print axioms case_a_salience_changes
#print axioms case_b_same_claim_worlds_differ
#print axioms case_b_drops_only_unwelcome_consenting_world
#print axioms hope_changes_salience_not_worlds
#print axioms prayer_changes_salience_not_worlds
#print axioms prayer_leaves_welcome_unsettled
#print axioms dreaming_does_not_admit_its_world
#print axioms reasoning_reweights_salience_on_fixed_mask
#print axioms inference_does_not_shrink_mask
#print axioms learning_admits_consensual_welcome
#print axioms learning_rejects_nonconsensual_welcome
#print axioms religion_admits_testimony_only_under_rule
#print axioms religion_without_rule_adds_no_worlds
#print axioms case_a_has_global_section
#print axioms specified_cover_overlap_has_no_global_section
#print axioms gf2_kiss_cover_has_a_solution
#print axioms gf2_conflict_has_no_solution
#print axioms agreeing_overlap_is_a_coboundary
#print axioms two_point_overlap_is_always_a_coboundary
#print axioms triangle_agreement_is_exact
#print axioms triangle_conflict_is_not_a_coboundary

end SameAssertion

namespace EvaluationSeparation

structure Packet where
  hasReporter : Bool
  hasContent : Bool
  hasStandard : Bool
  evidenceAdmissible : Bool
  hasIssuer : Bool
  hasMandate : Bool
  inScope : Bool
  deriving DecidableEq, Repr

structure SituatedPacket where
  packet : Packet
  salience : Nat
  confidence : Nat
  deriving DecidableEq, Repr

def reported (p : Packet) : Bool :=
  p.hasReporter && p.hasContent

def finding (p : Packet) : Bool :=
  reported p && p.hasStandard && p.evidenceAdmissible

def authorized (p : Packet) : Bool :=
  finding p && p.hasIssuer && p.hasMandate && p.inScope

def hostileReport : Packet := ⟨true, true, false, false, false, false, false⟩

def checkedFinding : Packet := ⟨true, true, true, true, false, false, false⟩

def outOfScope : Packet := ⟨true, true, true, true, true, true, false⟩

def mandated : Packet := ⟨true, true, true, true, true, true, true⟩

def inadmissible : Packet := ⟨true, true, true, false, true, true, true⟩

def loudHostile : SituatedPacket := ⟨hostileReport, 9, 9⟩

def loudFinding : SituatedPacket := ⟨checkedFinding, 9, 9⟩

theorem reported_does_not_entail_finding :
    reported hostileReport = true ∧ finding hostileReport = false := by
  decide

theorem finding_does_not_entail_authorization :
    finding checkedFinding = true ∧ authorized checkedFinding = false := by
  decide

theorem full_mandate_authorizes :
    authorized mandated = true := by
  decide

theorem no_standard_no_finding (p : Packet) (h : p.hasStandard = false) :
    finding p = false := by
  simp [finding, reported, h]

theorem inadmissible_evidence_no_finding (p : Packet) (h : p.evidenceAdmissible = false) :
    finding p = false := by
  simp [finding, h]

theorem no_mandate_no_authorization (p : Packet) (h : p.hasMandate = false) :
    authorized p = false := by
  simp [authorized, h]

theorem out_of_scope_no_authorization :
    finding outOfScope = true ∧ authorized outOfScope = false := by
  decide

theorem felt_hostile_is_not_a_misconduct_finding :
    reported hostileReport = true ∧
    finding hostileReport = false ∧
    authorized hostileReport = false := by
  decide

theorem high_salience_does_not_create_finding :
    loudHostile.salience = 9 ∧ finding loudHostile.packet = false := by
  decide

theorem high_confidence_does_not_create_authorization :
    loudFinding.confidence = 9 ∧
    finding loudFinding.packet = true ∧
    authorized loudFinding.packet = false := by
  decide

theorem salience_is_not_a_finding_parameter
    (a b : SituatedPacket) (h : a.packet = b.packet) :
    finding a.packet = finding b.packet := by
  rw [h]

theorem confidence_is_not_an_authorization_parameter
    (a b : SituatedPacket) (h : a.packet = b.packet) :
    authorized a.packet = authorized b.packet := by
  rw [h]

#print axioms reported_does_not_entail_finding
#print axioms finding_does_not_entail_authorization
#print axioms full_mandate_authorizes
#print axioms no_standard_no_finding
#print axioms inadmissible_evidence_no_finding
#print axioms no_mandate_no_authorization
#print axioms out_of_scope_no_authorization
#print axioms felt_hostile_is_not_a_misconduct_finding
#print axioms high_salience_does_not_create_finding
#print axioms high_confidence_does_not_create_authorization
#print axioms salience_is_not_a_finding_parameter
#print axioms confidence_is_not_an_authorization_parameter

end EvaluationSeparation

