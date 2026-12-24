/-
Experiment 005 — Cognition, evidence, and curriculum: formal layer.

GLM recovery assignment C. This file GENUINELY IMPORTS the existing Aleph
owners and composes them; nothing is restated. It compiles against an
assembled closure of the repository's pinned toolchain
(`leanprover/lean4:v4.33.0`, plain `lean`, `LEAN_PATH` at the assembled
root — the same standalone-build practice recorded in the repository's
receipts). The assembled closure covers these imports' dependency closure:

  Aleph.«0.0.0.0.2.Reports»                Report/Demand/Occasion/pi/keepCase
  Aleph.«0.0.0.0.3.Obstruction»            O/Factors/CriterionO/criterionO_blocks_factors
  Aleph.«0.0.0.0.4.Refinement»             Joint/rho/paired_separates/paired_factors
  Aleph.«0.0.0.0.5.AuthIncompleteness»     FactorsThrough/selfReceipt/toyValid/...
  Aleph.«0.0.0.0.7.CriterionRetention»     ExactRecovery/JudgedRecovery/RetainsAt
  Aleph.«1.1.3.0.0.WitnessedReasoning»     Theory/Derivable/Models/CheckedTrace
  Aleph.«1.1.3.0.1.ExecutableReasoning»    checkStep/replay/checkProof/replay_sound
  Aleph.«1.2.0.0.45.SituatedInquiry»       rehearsal/transfer, InquiryVerdict
  Aleph.«0.8.6.0.0.ProposalFidelityCore»   ScopedChecker/run/violatesOn/boundary checks

Referenced but not imported here (owner-verified, outside this closure):
  Aleph.«0.8.6.0.2.DetectorCustody», Aleph.«0.8.6.0.3.AuthorityFirewall»,
  Aleph.«1.2.0.0.46.SummarySufficiency» (recovered in experiment 004's artifact),
  Aleph.«1.0.0.0.24.RetainedProfileCecBridge» (different import chain).

New work (namespaced `Cec.Bridge`): the six finite example pairs required by
the assignment and the answer-versus-criterion separation, all composed from
the imported declarations. An embedded `#print axioms` audit closes the file.

AuthorityEffect: None. Nothing here claims general intelligence, consciousness,
alignment, or autonomous authority; a finite teaching experiment establishes
only the kernel-checked statements below on their declared finite carriers.
-/

import Aleph.«0.0.0.0.2.Reports»
import Aleph.«0.0.0.0.3.Obstruction»
import Aleph.«0.0.0.0.4.Refinement»
import Aleph.«0.0.0.0.5.AuthIncompleteness»
import Aleph.«0.0.0.0.7.CriterionRetention»
import Aleph.«1.1.3.0.0.WitnessedReasoning»
import Aleph.«1.1.3.0.1.ExecutableReasoning»
import Aleph.«1.2.0.0.45.SituatedInquiry»
import Aleph.«0.8.6.0.0.ProposalFidelityCore»

/-! ## Bridge: answer reproduction versus criterion preservation, and the six example pairs -/

namespace Cec.Bridge

/-- BRIDGE (item 1, answer reproduction). A hardcoded answer is reproduced on
every query, yet no checked trace warrants it in the empty theory: the
reproduced answer and the preserved criterion are different achievements.
Composition of the imported `WitnessedReasoning.inert_seed_derives_nothing`
with `checked_trace_derivable`. -/
theorem hardcoded_answer_without_criterion (a : Nat) :
    ((fun (_ : Unit) => a) () = a) ∧
      ¬ ∃ trace, WitnessedReasoning.CheckedTrace (WitnessedReasoning.EmptyTheory Nat) trace ∧ a ∈ trace := by
  refine ⟨rfl, ?_⟩
  rintro ⟨trace, htrace, hmem⟩
  exact WitnessedReasoning.inert_seed_derives_nothing a
    (WitnessedReasoning.checked_trace_derivable htrace a hmem)

/-- BRIDGE (item 1, criterion preservation, positive). When the fact is in the
theory, the answer is derivable, a one-step checked trace stores the
criterion, and the verdict holds in every model. -/
theorem warranted_answer_preserves_criterion (T : WitnessedReasoning.Theory Nat) (a : Nat)
    (hT : T.fact a) :
    WitnessedReasoning.Derivable T a ∧
      ∃ trace, WitnessedReasoning.CheckedTrace T trace ∧ a ∈ trace ∧
        (∀ v, WitnessedReasoning.Models T v → v a) :=
  ⟨WitnessedReasoning.Derivable.fact a hT,
   ⟨[a], WitnessedReasoning.CheckedTrace.step WitnessedReasoning.CheckedTrace.empty
      (Or.inl hT), by simp,
    fun v hv => WitnessedReasoning.derivation_sound (WitnessedReasoning.Derivable.fact a hT) hv⟩⟩

/-- BRIDGE (item 2). The toy contract: an always-true authorizer is correct on
the accepting packet and wrong overall, and the evidence receipt cannot
warrant any total authorizer. -/
theorem correct_answer_incorrect_criterion :
    ((fun (_ : AuthorizationIncompleteness.Packet) => true) ⟨true⟩
        = AuthorizationIncompleteness.toyValid ⟨true⟩) ∧
      ¬ (∀ p : AuthorizationIncompleteness.Packet,
          (fun _ => true) p = AuthorizationIncompleteness.toyValid p) ∧
      ¬ (∃ authorize : Unit → Bool,
          AuthorizationIncompleteness.FactorsThrough
            AuthorizationIncompleteness.selfReceipt
            AuthorizationIncompleteness.toyValid authorize) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true (h ⟨false⟩).symm
  · exact AuthorizationIncompleteness.self_receipt_blocks_authorization

/-- BRIDGE (item 3). The complete report answers correctly everywhere, but the
evidence receipt alone remains insufficient: a correct answer is not a
sufficient-evidence certificate. -/
theorem correct_answer_without_sufficient_evidence :
    (∀ p : AuthorizationIncompleteness.Packet,
        AuthorizationIncompleteness.completeReceipt p
          = AuthorizationIncompleteness.toyValid p) ∧
      ¬ (∃ authorize : Unit → Bool,
          AuthorizationIncompleteness.FactorsThrough
            AuthorizationIncompleteness.selfReceipt
            AuthorizationIncompleteness.toyValid authorize) := by
  refine ⟨fun _ => rfl, ?_⟩
  exact AuthorizationIncompleteness.self_receipt_blocks_authorization

/-- BRIDGE (item 4, positive control). A criterion-retaining re-encoding of
the occasions: the injective encoding with its left inverse recovers each
case exactly, so the equality criterion is retained under the change of
presentation. Composition of the imported
`Aleph.Relation.exactRecovery_implies_judgedRecovery`. -/
def encodeOccasion : Aleph.Report.Occasion → Nat
  | .alpha => 0
  | .omega => 1

def decOccasion : Nat → Aleph.Report.Occasion := fun n => if n = 0 then .alpha else .omega

theorem occasion_reencoding_roundtrip :
    Aleph.Relation.ExactRecovery encodeOccasion decOccasion := by
  intro x
  cases x <;> simp [encodeOccasion, decOccasion]

theorem criterion_retained_under_reencoding :
    Aleph.Relation.JudgedRecovery (fun a b : Aleph.Report.Occasion => a = b)
      (fun (_ : Unit) r => r) () encodeOccasion decOccasion :=
  Aleph.Relation.exactRecovery_implies_judgedRecovery (fun _ => rfl)
    occasion_reencoding_roundtrip

/-- BRIDGE (item 4, negative control). A collapsing encoding with a constant
retraction loses the equality criterion: judged recovery fails at the erased
distinction, and exact recovery fails too. -/
theorem collapsing_encoding_loses_criterion :
    ¬ Aleph.Relation.JudgedRecovery (fun a b : Aleph.Report.Occasion => a = b)
        (fun (_ : Unit) r => r) ()
        (fun _ : Aleph.Report.Occasion => (0 : Nat)) (fun _ : Nat => Aleph.Report.Occasion.omega) ∧
      ¬ Aleph.Relation.ExactRecovery (fun _ : Aleph.Report.Occasion => (0 : Nat))
          (fun _ : Nat => Aleph.Report.Occasion.omega) := by
  constructor
  · intro h
    exact Aleph.Report.cases_distinct (h Aleph.Report.Occasion.alpha).symm
  · intro h
    exact Aleph.Report.cases_distinct (h Aleph.Report.Occasion.alpha).symm

/-- BRIDGE (item 5). Repetition success does not transfer: the shortcut is
exact on the rehearsed surface and wrong on the transfer surface, while the
structural rule is exact on both. Packaging of the imported
`SituatedInquiry.rehearsal_succeeds_locally_fails_transfer`. -/
theorem repetition_success_does_not_transfer :
    (∀ x, SituatedInquiry.rehearsalShortcut .rehearsedSurface x
            = SituatedInquiry.surfaceQuestion .rehearsedSurface x) ∧
      ∃ x, SituatedInquiry.rehearsalShortcut .novelTransferSurface x
            ≠ SituatedInquiry.surfaceQuestion .novelTransferSurface x ∧
        SituatedInquiry.structuralRule .novelTransferSurface x
          = SituatedInquiry.surfaceQuestion .novelTransferSurface x := by
  refine ⟨fun x => rfl, ⟨true, ?_, rfl⟩⟩
  decide

/-- Fenced positive control only (not substantive or minimal repair discovery).
Once the obstruction `O pi keepCase` is witnessed on the occasions, adjoining
the demand itself via `Aleph.Refinement.rho` necessarily factors `keepCase`
and separates the witnessed pair. This does not establish that a useful,
compatible, or minimal repair has been found. Composition of
`Aleph.Refinement.paired_factors` with `Aleph.Refinement.paired_separates`. -/
theorem correction_after_witnessed_obstruction :
    (∃ d : Aleph.Mark.Presentation × Aleph.Report.Occasion → Aleph.Report.Occasion,
        ∀ x, d (Aleph.Refinement.rho x) = Aleph.Report.keepCase x)
      ∧ Aleph.Refinement.rho Aleph.Report.Occasion.alpha
          ≠ Aleph.Refinement.rho Aleph.Report.Occasion.omega := by
  have h1 := Aleph.Refinement.paired_factors
  have h2 := Aleph.Refinement.paired_separates
  exact ⟨h1, h2⟩

/-- BRIDGE (item 6, refusal). When the evidence cannot resolve a distinction,
no total authorizer exists and the bounded checker refuses instead of
refuting or supporting: refusal is a distinct verdict, not a failure.
Composition of the imported `AuthorizationIncompleteness.
split_fiber_blocks_total_authorization` with the recovered
`SituatedInquiry.runBoundedCheck` controls. -/
theorem refuse_when_evidence_cannot_resolve (budget needed : Nat) (targetHolds : Bool)
    (hShort : budget < needed) :
    ¬ (∃ authorize : Unit → Bool,
        AuthorizationIncompleteness.FactorsThrough
          AuthorizationIncompleteness.selfReceipt
          AuthorizationIncompleteness.toyValid authorize) ∧
      SituatedInquiry.runBoundedCheck budget needed targetHolds
        = .refusedBudget ∧
      SituatedInquiry.runBoundedCheck budget needed targetHolds
        ≠ .refuted ∧
      SituatedInquiry.runBoundedCheck budget needed targetHolds
        ≠ .supported := by
  have h1 := AuthorizationIncompleteness.self_receipt_blocks_authorization
  have h2 := SituatedInquiry.budget_exhaustion_not_refuted budget needed targetHolds hShort
  have h3 := SituatedInquiry.budget_exhaustion_not_supported budget needed targetHolds hShort
  exact ⟨h1, h2.1, h2.2, h3⟩

/-- BRIDGE (executable criterion preservation). A checked lesson replays: the
imported checker accepts the demo lesson, and the imported soundness theorem
lifts the accepted `Bool` to a derivation of the goal. The answer is
reproduced because the criterion was preserved and replayed, not because it
was hardcoded. -/
def demoRule : WitnessedReasoning.Executable.FiniteRule := ⟨[0], 1⟩

def demoTheory : WitnessedReasoning.Executable.FiniteTheory :=
  ⟨["a", "b"], [0], [demoRule]⟩

def demoLesson : List WitnessedReasoning.Executable.IndexStep :=
  [(WitnessedReasoning.Executable.IndexStep.mk 0 none []),
    (WitnessedReasoning.Executable.IndexStep.mk 1 (some 0) [0])]

theorem demo_lesson_checked :
    WitnessedReasoning.Executable.checkProof demoTheory 1
      ⟨demoTheory, 1, demoLesson⟩ = true := by
  decide

theorem demo_lesson_derives_goal :
    WitnessedReasoning.Derivable demoTheory.abstract 1 :=
  WitnessedReasoning.Executable.checkProof_sound demo_lesson_checked

end Cec.Bridge

/-! ## Finite executable witnesses -/

namespace Cec.Witness

/- Witness: the toy contract's split fiber. -/
#eval decide (AuthorizationIncompleteness.selfReceipt ⟨true⟩ = AuthorizationIncompleteness.selfReceipt ⟨false⟩)
#eval decide (AuthorizationIncompleteness.toyValid ⟨true⟩ ≠ AuthorizationIncompleteness.toyValid ⟨false⟩)

/- Witness: a one-rule lesson replays. -/
#eval decide (WitnessedReasoning.Executable.replay Cec.Bridge.demoTheory [] Cec.Bridge.demoLesson
  = some [0, 1])
#eval decide (WitnessedReasoning.Executable.checkProof Cec.Bridge.demoTheory 1
  ⟨Cec.Bridge.demoTheory, 1, Cec.Bridge.demoLesson⟩ = true)

/- Witness: the hardened surfaces. -/
#eval decide (SituatedInquiry.rehearsalShortcut .novelTransferSurface true
  ≠ SituatedInquiry.surfaceQuestion .novelTransferSurface true)
#eval decide (SituatedInquiry.structuralRule .novelTransferSurface true
  = SituatedInquiry.surfaceQuestion .novelTransferSurface true)

/- Witness: budget refusal is its own verdict. -/
#eval decide (SituatedInquiry.runBoundedCheck 0 1 true = .refusedBudget)

end Cec.Witness

#print axioms Cec.Bridge.hardcoded_answer_without_criterion
#print axioms Cec.Bridge.warranted_answer_preserves_criterion
#print axioms Cec.Bridge.correct_answer_incorrect_criterion
#print axioms Cec.Bridge.correct_answer_without_sufficient_evidence
#print axioms Cec.Bridge.occasion_reencoding_roundtrip
#print axioms Cec.Bridge.criterion_retained_under_reencoding
#print axioms Cec.Bridge.collapsing_encoding_loses_criterion
#print axioms Cec.Bridge.repetition_success_does_not_transfer
#print axioms Cec.Bridge.correction_after_witnessed_obstruction
#print axioms Cec.Bridge.refuse_when_evidence_cannot_resolve
#print axioms Cec.Bridge.demo_lesson_checked
#print axioms Cec.Bridge.demo_lesson_derives_goal
