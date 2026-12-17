import Aleph.«0.8.6.0.0.ProposalFidelityCore»
import Aleph.«0.8.6.0.2.DetectorCustody»
import Aleph.«0.8.6.0.3.AuthorityFirewall»

/-!
# PFP 011 — ArchiveReplay
Source: `ANA-050-PFP/011_recreated_demos_and_proposal_fidelity_evidence/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: 1a52ab8b8261e54768fa1863e62352dc8ef17f39
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

Archive paper: preserve separate source/task/checker/execution identities and corrections without erasing old claims. Exact counts represent declared tasks only.

Retained obligations / evidence (not implied by the Lean fragment):
No standalone claim ledger found at base. The manuscript's mechanism inventory, historical self-falsification findings, source archive, individual demo evidence, dispatch surface, meron empirical receipts and replay corrections are retained. This file neither reruns nor establishes equivalence of recreated demos.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.bound_accept_wrong_task
#check Aleph.Discovery.Pfp.bound_accept_wrong_witness
#check Aleph.Discovery.Pfp.bound_accept_wrong_checker
#check Aleph.Discovery.Pfp.subset_verify_blind
#check Aleph.Discovery.Pfp.custody_acceptance_not_authority
#check Aleph.Discovery.Pfp.clean_scan_without_coverage
#check Aleph.Discovery.Pfp.no_authorization_decoder

namespace PFPReview.F011

/-- Source identity, execution identity, and task identity have separate
bindings. Equality of one field cannot authorize replacing another. -/
structure ReplayKey where
  source : Nat
  task : Nat
  checker : Nat
  execution : Nat
deriving DecidableEq

def SameTask (a b : ReplayKey) : Prop :=
  a.source = b.source ∧ a.task = b.task ∧ a.checker = b.checker

theorem execution_identity_not_source :
    ∃ a b : ReplayKey, a.execution = b.execution ∧ ¬ SameTask a b :=
  ⟨⟨1,2,3,4⟩,⟨0,2,3,4⟩,rfl,by simp [SameTask]⟩

theorem same_scalars_not_same_task {a b : ReplayKey}
    (h : a.task ≠ b.task) : ¬ SameTask a b := fun hx => h hx.2.1

inductive EvidenceState where
  | historical | reproduced | notRun | corrected | refused
deriving DecidableEq

structure Entry where
  key : ReplayKey
  state : EvidenceState

/-- A correction appends a new entry, preserving all recorded earlier
evidence, including the false acceptance it corrects. -/
def correct (history : List Entry) (new : Entry) : List Entry := new :: history

theorem prior_entry_retained (history : List Entry) (new prior : Entry)
    (h : prior ∈ history) : prior ∈ correct history new := by
  exact List.mem_cons_of_mem new h

/-- Manuscript appendix C001–C060, G01–G25. Count distinct declared tasks;
not a count of fresh executions. -/
def declaredTaskCounts : List Nat := [10,10,10,10,10,10,25]
theorem declared_task_count : declaredTaskCounts.sum = 85 := rfl

end PFPReview.F011
