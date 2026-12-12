import Aleph.«1.1.0.0.191.WolandAcceptanceSuccessor»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/WolandSuccessorRecheck.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Woland successor recheck
At Anomalon revision `063b897e8bd41368c808b0ea7af3033c87079144`,
`recheck_pairs` selects valid replay pairs newest first and `checker_verdict`
decides from the first pair only. The successor is already admitted and current.
The original bound check and any successor observation here are replay pairs.
The final candidate and its manifest are held in host custody.
-/

namespace WitnessedDifference.WolandSuccessorRecheck

open WolandFinalCandidate (Manifest)

inductive Exit where
  | zero
  | nonzero

inductive Recheck where
  | blocked
  | completed (bindingMatches : Bool) (manifest : Manifest) (exit : Exit)

inductive Verdict where
  | currentAcceptanceUnchecked
  | lastRecheckBlocked
  | checkBindingMismatch
  | checkNotOnFinalCandidate
  | checkPassed
  | checkFailed

inductive ReplayPair where
  | original (exit : Exit)
  | successor (recheck : Recheck)

/-- The old pair remains last until a successor pair is recorded. -/
def lastReplayPair (old : Exit) : Option Recheck → ReplayPair
  | none => .original old
  | some recheck => .successor recheck

def verdict (old : Exit) (latest : Option Recheck) (finalManifest : Manifest) : Verdict :=
  match lastReplayPair old latest with
  | .original _ => .currentAcceptanceUnchecked
  | .successor .blocked => .lastRecheckBlocked
  | .successor (.completed false _ _) => .checkBindingMismatch
  | .successor (.completed true checkedManifest exit) =>
    if checkedManifest = finalManifest then
      match exit with
      | .zero => .checkPassed
      | .nonzero => .checkFailed
    else
      .checkNotOnFinalCandidate

theorem original_exit_irrelevant (first second : Exit) (latest : Option Recheck)
    (finalManifest : Manifest) :
    verdict first latest finalManifest = verdict second latest finalManifest := by
  cases latest <;> rfl

theorem prior_recheck_stays_open (old : Exit) (finalManifest : Manifest) :
    verdict old none finalManifest = .currentAcceptanceUnchecked := rfl

theorem blocked_successor_stays_open (old : Exit) (finalManifest : Manifest) :
    verdict old (some .blocked) finalManifest = .lastRecheckBlocked := rfl

theorem binding_mismatch_precedes_manifest (old exit : Exit) (checkedManifest finalManifest : Manifest) :
    verdict old (some (.completed false checkedManifest exit)) finalManifest = .checkBindingMismatch :=
  rfl

theorem changed_manifest_precedes_exit (old exit : Exit) (checkedManifest finalManifest : Manifest)
    (changed : checkedManifest ≠ finalManifest) :
    verdict old (some (.completed true checkedManifest exit)) finalManifest = .checkNotOnFinalCandidate :=
  if_neg changed

theorem current_final_exit_decides (old exit : Exit) (finalManifest : Manifest) :
    verdict old (some (.completed true finalManifest exit)) finalManifest =
      (match exit with
       | .zero => .checkPassed
       | .nonzero => .checkFailed) := if_pos rfl

end WitnessedDifference.WolandSuccessorRecheck
