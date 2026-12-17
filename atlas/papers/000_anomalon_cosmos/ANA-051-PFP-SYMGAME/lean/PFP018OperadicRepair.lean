import Aleph.«0.8.6.1.0.OperadicInterface»
import Aleph.«0.8.6.0.2.DetectorCustody»

/-!
# PFP 018 — OperadicRepair
Source: `ANA-050-PFP/018_pfp_operadic_composition_and_bounded_ddc_repair/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: 23da2cb9666f7033baa3d7f46fc0f1856fecfd91
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

§§2–5 preserve ordered typed ports, exact subcolour, trace C/R/E/I/M/T, request identity, before/after disposition including controls and check identity. Canonical OperadicInterface owns the complete guarded interface, not just equality of arbitrary IDs.

Retained obligations / evidence (not implied by the Lean fragment):
Actual patch application, isolated working copy, callbacks, source hashes, exact process exit codes and original-file byte identity require source implementation and tests. No general DDC calculus, code correctness, sandbox security, automated candidate discovery, deployment, or host permission inferred.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.refinesPort_antisymm
#check Aleph.Discovery.Pfp.checkExactSub_ok_iff
#check Aleph.Discovery.Pfp.plug_some_iff
#check Aleph.Discovery.Pfp.plug_fields
#check Aleph.Discovery.Pfp.plug_cost_add
#check Aleph.Discovery.Pfp.match_not_fidelity
#check Aleph.Discovery.Pfp.admission_ok_iff
#check Aleph.Discovery.Pfp.traceCheck_sound_complete
#check Aleph.Discovery.Pfp.trace_missing_step_refused
#check Aleph.Discovery.Pfp.trace_reordered_refused
#check Aleph.Discovery.Pfp.worked_example_repaired
#check Aleph.Discovery.Pfp.control_regression_detected
#check Aleph.Discovery.Pfp.disposition_dropped_check_refused
#check Aleph.Discovery.Pfp.disposition_extra_check_refused
#check Aleph.Discovery.Pfp.disposition_reordered_checks_refused
#check Aleph.Discovery.Pfp.disposition_duplicate_id_refused
#check Aleph.Discovery.Pfp.repaired_not_admission
#check Aleph.Discovery.Pfp.request_identity_separates

namespace PFPReview.F018

/-- §2. Candidate identity is patch identity; request identity also
binds source, objective, allowed writes and checks. The digest function
is supplied outside this extensional request type. -/
structure Request where
  source : Nat
  objective : Nat
  allowedWrites : List Nat
  patch : Nat
  checks : List Nat
deriving DecidableEq

theorem equal_patch_different_request :
    ∃ r s : Request, r.patch = s.patch ∧ r ≠ s :=
  ⟨⟨1,2,[3],4,[5]⟩,⟨6,2,[3],4,[5]⟩,rfl,by decide⟩

/-- §4: reproduce the stated positive branch and control, as actual
functions on Int (not a standalone claim about all inputs). -/
def before (n : Int) : Int := if n < 0 then n else n - 1
def after (n : Int) : Int := if n < 0 then n else n + 1

theorem before_positive_fails : before 2 ≠ 3 := by decide
theorem after_positive_passes : after 2 = 3 := by decide
theorem control_preserved (n : Int) (hn : n < 0) :
    before n = after n := by simp [before,after,hn]

end PFPReview.F018
