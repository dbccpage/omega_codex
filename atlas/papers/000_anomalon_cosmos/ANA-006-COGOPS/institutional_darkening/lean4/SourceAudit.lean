import CognitiveWarfare.SuppressionCorrection
import InstitutionalCorrection
import SuppressionEdition

namespace InstitutionalDarkAge.SourceAudit

/-- A published 0.2 input violating its stated distinct-voice terms. -/
def archivedSelfBlock : SuppressionEdition.Attempt :=
  { SuppressionEdition.exampleBlocked with blockingVoice := 1 }

theorem archived_self_block_exposes_payload :
    SuppressionEdition.classify archivedSelfBlock = .suppressionOfCorrection ∧
    SuppressionEdition.exposedPayload archivedSelfBlock = 3 ∧
    SuppressionEdition.classify { archivedSelfBlock with logged := false } =
      .droppedSuppression := by
  decide

/-- The archived report differs from the world bit under literal decoding.
    Reversing the fixed encoding recovers the bit for every voice. -/
theorem invert_colluding_report (i : InstitutionalCorrection.ObsId) (w : Bool) :
    (!InstitutionalCorrection.colludingReport i w) = w := by
  cases w <;> rfl

#print axioms archived_self_block_exposes_payload
#print axioms invert_colluding_report

end InstitutionalDarkAge.SourceAudit
