import Aleph.«0.8.6.0.2.DetectorCustody»
import Aleph.«1.1.0.0.10.DetectorAdmissionLemmas»
import Aleph.«0.8.6.0.1.ReentryScopeFuel»

/-!
# PFP 003 — DetectorAdmission
Source: `ANA-050-PFP/003_pfp_host_admitted_failure_detectors/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: a7383c31a93cb373bcb31f2f879a3be719e27719
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

P3-01,05–06: typed transaction rollback and fuel accounting. Appendix A exact two-signal / Hill threshold / screen-execute results are referenced from their stronger canonical module (P3-20–22,28–29).

Retained obligations / evidence (not implied by the Lean fragment):
The concrete baseline and corrected empty-batch behavior differ: preserve source tests P3-01–07. P3-08–19,23–27,30 and live-study NOT_RUN are retained source evidence; abstract process does not establish native integration, actual regex behavior, Bernoulli confidence bounds, or experimental effects.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.calibration_complete_iff
#check Aleph.Discovery.Pfp.calibration_omitted_class_counterexample
#check Aleph.Discovery.Pfp.and_sound_of_left
#check Aleph.Discovery.Pfp.or_sound
#check Aleph.Discovery.Pfp.bound_accept_sound
#check Aleph.Discovery.Pfp.admission_scope_not_widened
#check WitnessedDifference.DetectorAdmissionLemmas.lemma_a_reach_baseline
#check WitnessedDifference.DetectorAdmissionLemmas.lemma_a_reach_current
#check WitnessedDifference.DetectorAdmissionLemmas.hill_half_iff
#check WitnessedDifference.DetectorAdmissionLemmas.hill_half_count_attained
#check WitnessedDifference.DetectorAdmissionLemmas.sound_all_iff
#check WitnessedDifference.DetectorAdmissionLemmas.never_rejects_all_iff

namespace PFPReview.F003

/-- §4. A processed batch spends one fuel unit even if refused. State
rollback restores application state, not budget. No native-port certification
is inferred from a candidate. -/
structure HostState (S : Type) where
  state : S
  fuel : Nat

inductive Outcome where
  | accepted | refused | exhausted
deriving DecidableEq

def process {S : Type} (apply : S → Option S) (h : HostState S) :
    Outcome × HostState S :=
  match h.fuel with
  | 0 => (.exhausted, h)
  | n + 1 =>
    match apply h.state with
    | none => (.refused, ⟨h.state, n⟩)
    | some s => (.accepted, ⟨s, n⟩)

theorem refused_batch_rollback {S : Type} (apply : S → Option S)
    (s : S) (n : Nat) (hr : apply s = none) :
    process apply ⟨s, n + 1⟩ = (.refused, ⟨s, n⟩) := by
  simp [process, hr]

theorem accepted_batch_charged {S : Type} (apply : S → Option S)
    (s t : S) (n : Nat) (ha : apply s = some t) :
    process apply ⟨s, n + 1⟩ = (.accepted, ⟨t, n⟩) := by
  simp [process, ha]

theorem exhausted_no_application {S : Type} (apply : S → Option S) (s : S) :
    process apply ⟨s, 0⟩ = (.exhausted, ⟨s, 0⟩) := rfl

/-- Phrase matches cannot distinguish truth if two inputs share the exact
feature but have opposite valid-answer status. -/
theorem feature_blindness {X F : Type} (feature : X → F)
    (valid : X → Bool) (x y : X) (he : feature x = feature y)
    (hv : valid x ≠ valid y) :
    ¬ ∃ detect : F → Bool, ∀ z, detect (feature z) = valid z := by
  rintro ⟨d, hd⟩
  apply hv
  rw [← hd x, ← hd y, he]

end PFPReview.F003
