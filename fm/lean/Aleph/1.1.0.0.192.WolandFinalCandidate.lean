import WitnessedDifference.FiberMinimaxAcceptor

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/WolandFinalCandidate.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Woland final-candidate check

Source: Anomalon commit `063b897e8bd41368c808b0ea7af3033c87079144`,
`omega_engine_woland/use_cases/teamwork/verdict.py`, function `checker_verdict`.
The attached milestone ladder cites `1a6fad47e`, whose
verdict file has the same Git blob.

Fix the task, checker, command and acceptance source. The latest recheck is
the one requested by the run, its bindings match, and it completed with exit
status zero. There is one fixed artifact path. The two digest values represent
different reported manifests at that path. The observation grant supplies the
host's comparison of the checked and final manifests. Manifest custody is
assumed. The result concerns the check verdict. AuthorityEffect: None.
-/

namespace WitnessedDifference.WolandFinalCandidate

inductive Manifest where
  | checked
  | changed
  deriving DecidableEq

inductive Ending where
  | unchanged
  | changed

inductive OpenReason where
  | finalManifestUnobserved
  | checkNotOnFinalCandidate

inductive Verdict where
  | checkPassed
  | openResidual (reason : OpenReason)

/-- The report identifies the manifest inspected by the fixed passing recheck. -/
def recheckReport (_ : Ending) : Manifest := .checked

def finalManifest : Ending → Manifest
  | .unchanged => .checked
  | .changed => .changed

/-- The target is the source verdict under this slice's binding assumptions. -/
def target (ending : Ending) : Verdict :=
  if recheckReport ending = finalManifest ending then
    .checkPassed
  else
    .openResidual .checkNotOnFinalCandidate

/-- A grant exposes the result of manifest comparison under host custody. -/
def observeMatch (grant : Bool) (ending : Ending) : Option Bool :=
  if grant then some (decide (recheckReport ending = finalManifest ending)) else none

/-- The original passing report is fixed. Only the comparison result can vary. -/
def decode : Option Bool → Verdict
  | some true => .checkPassed
  | some false => .openResidual .checkNotOnFinalCandidate
  | none => .openResidual .finalManifestUnobserved

theorem no_exact_recheck_decoder (decoder : Manifest → Verdict) :
    ¬ ∀ ending, decoder (recheckReport ending) = target ending := by
  apply FiberMinimaxAcceptor.no_exact_evaluator_of_collision recheckReport target
  · intro x y sameReport
    exact congrArg decoder sameReport
  · exact ⟨.unchanged, .changed, rfl, by intro h; cases h⟩

theorem sound_recheck_decoder_cannot_pass (decoder : Manifest → Verdict)
    (sound : ∀ ending, decoder (recheckReport ending) = .checkPassed →
      target ending = .checkPassed) :
    ∀ ending, decoder (recheckReport ending) ≠ .checkPassed := by
  intro ending passes
  have changedPasses : decoder (recheckReport .changed) = .checkPassed := passes
  have wrong : target .changed = .checkPassed := sound .changed changedPasses
  cases wrong

theorem decode_granted (ending : Ending) :
    decode (observeMatch true ending) = target ending := by
  cases ending <;> rfl

theorem decode_withheld (ending : Ending) :
    decode (observeMatch false ending) = .openResidual .finalManifestUnobserved := rfl

end WitnessedDifference.WolandFinalCandidate
