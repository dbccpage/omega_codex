import Aleph.«1.1.0.0.192.WolandFinalCandidate»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/WolandAcceptanceSuccessor.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Woland acceptance successor

Source: Anomalon `063b897e8bd41368c808b0ea7af3033c87079144`,
`omega_engine_woland/use_cases/teamwork/verdict.py` (`checker_verdict` and
`current_acceptance_mismatch`), with the successor from `tests/test_teamwork_verdict.py`.
The last recheck is still the original, correctly bound exit-zero check.
Both requirements use the same checker. The admitted successor changes the
command and source ID. Manifest custody and successor admission are premises.
-/

namespace WitnessedDifference.WolandAcceptanceSuccessor

open WolandFinalCandidate (Manifest)

inductive Acceptance where
  | original
  | successor
  deriving DecidableEq

inductive AcceptanceMismatch where
  | command
  | source

inductive Verdict where
  | checkPassed
  | checkNotOnFinalCandidate
  | currentAcceptanceUnchecked (mismatch : AcceptanceMismatch)

structure Ending where
  acceptance : Acceptance
  finalManifest : Manifest

/-- The original command and source both use the first value. The source fixture
changes both values and keeps the checker fixed. -/
def acceptanceFields : Acceptance → Bool × Bool
  | .original => (false, false)
  | .successor => (true, true)

def mismatchWithOriginal (current : Acceptance) : Option AcceptanceMismatch :=
  let checked := acceptanceFields .original
  let effective := acceptanceFields current
  if checked.1 ≠ effective.1 then some .command
  else if checked.2 ≠ effective.2 then some .source
  else none

def verdict (ending : Ending) : Verdict :=
  match mismatchWithOriginal ending.acceptance with
  | some mismatch => .currentAcceptanceUnchecked mismatch
  | none =>
    if ending.finalManifest = .checked then .checkPassed else .checkNotOnFinalCandidate

theorem pass_iff_current_and_final (ending : Ending) :
    verdict ending = .checkPassed ↔
      ending.acceptance = .original ∧ ending.finalManifest = .checked := by
  cases ending with
  | mk acceptance finalManifest =>
    cases acceptance <;> cases finalManifest
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    · constructor
      · intro h
        cases h
      · intro h
        cases h.2
    · constructor
      · intro h
        cases h
      · intro h
        cases h.1
    · constructor
      · intro h
        cases h
      · intro h
        cases h.1

theorem successor_precedes_manifest (finalManifest : Manifest) :
    verdict ⟨.successor, finalManifest⟩ = .currentAcceptanceUnchecked .command := rfl

theorem no_exact_acceptance_only_decoder (decode : Acceptance → Verdict) :
    ¬ ∀ ending, decode ending.acceptance = verdict ending := by
  intro exactOn
  have collision := (exactOn ⟨.original, .checked⟩).symm.trans (exactOn ⟨.original, .changed⟩)
  change Verdict.checkPassed = Verdict.checkNotOnFinalCandidate at collision
  cases collision

theorem no_exact_manifest_only_decoder (decode : Manifest → Verdict) :
    ¬ ∀ ending, decode ending.finalManifest = verdict ending := by
  intro exactOn
  have collision := (exactOn ⟨.original, .checked⟩).symm.trans (exactOn ⟨.successor, .checked⟩)
  change Verdict.checkPassed = Verdict.currentAcceptanceUnchecked .command at collision
  cases collision

end WitnessedDifference.WolandAcceptanceSuccessor
