import Aleph.«0.4.1.13.4.FiniteObstruction»
import Aleph.«0.8.6.0.0.ProposalFidelityCore»
import Aleph.«0.8.6.0.3.AuthorityFirewall»
import Aleph.«0.8.6.0.2.DetectorCustody»

/-!
# PFP 009 — AdversarialGates
Source: `ANA-050-PFP/009_pfp_adversarial_dialectics_and_terminal_reality_gates/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: 66d42310c9ee9977a5c47f0b7d74fe89dc818b94
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

Appendix F1/F2/F3/F4: cochain replacement vs potential movement, keyword blindness and bound receipt. Native decision authority is still a separate source contract. Preserve legitimate false controls, not just success cases.

Retained obligations / evidence (not implied by the Lean fragment):
G009-01–18 audit provenance and original falsifier evidence, including exact 10-trial counts and corrected host behavior. Original Level15AuthorityCalculus, SLevel, RuntimeLimits and TriggerNotLicense proofs/axiom evidence stay in the archive. No claim of executing corrected gate.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.report_replacement_changes_question
#check Aleph.Discovery.Pfp.residual_update_identity
#check Aleph.Discovery.Pfp.residual_not_auth
#check Aleph.Discovery.Pfp.no_residual_extractor
#check Aleph.Discovery.Pfp.no_authorization_decoder
#check Aleph.Discovery.Pfp.roleFailure_not_factor_through_erasure
#check Aleph.Discovery.Pfp.halt_without_gates_not_certified
#check Aleph.Discovery.Pfp.bound_accept_sound

namespace PFPReview.F009

/-- §3, G009-02/14. A cycle's report sum is unchanged by subtracting
potential differences. Replacing the report with all zeros is not that move. -/
theorem subtract_coboundary_invariant (a b c u v w : Int) :
    (a-(v-u))+(b-(w-v))+(c-(u-w)) = a+b+c := by omega

theorem lift_zero_changes_observation :
    (1+1+1 : Int) ≠ 0 := by decide

/-- Appendix A, F2. A keyword-only gate admits or refuses identical
features identically, even when the underlying semantic verdict differs. -/
theorem keyword_gate_cannot_discriminate {Text Key : Type}
    (key : Text → Key) (check : Key → Bool) (a b : Text)
    (h : key a = key b) : check (key a) = check (key b) :=
  congrArg check h

/-- G009-16/18: bound acceptance must relate the *actual candidate* to
the original checker result, not trust a generated receipt label. -/
structure CheckedReceipt (Candidate : Type) where
  candidate : Candidate
  accepted : Bool

def admissible {Candidate : Type} [DecidableEq Candidate]
    (r : CheckedReceipt Candidate) (target : Candidate) : Bool :=
  decide (r.candidate = target) && r.accepted

theorem candidate_swap_refused {Candidate : Type} [DecidableEq Candidate]
    (r : CheckedReceipt Candidate) (target : Candidate)
    (h : r.candidate ≠ target) : admissible r target = false := by
  simp [admissible,h]

theorem receipt_not_semantics {Candidate : Type} [DecidableEq Candidate]
    (r : CheckedReceipt Candidate) (R : Candidate → Prop)
    (sound : r.accepted = true → R r.candidate) (target : Candidate)
    (h : admissible r target = true) : R target := by
  simp [admissible, Bool.and_eq_true] at h
  exact h.1 ▸ sound h.2

end PFPReview.F009
