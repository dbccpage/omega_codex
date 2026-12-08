/-
GENESIS-007: Governed Swarm Mechanization (Basic.lean)
AuthorityEffect: None.
-/

inductive ProposalStatus
  | proposedOnly
  | admitted
  | refused
  deriving DecidableEq, Repr

structure CandidatePacket where
  producerId : String
  locus : String
  status : ProposalStatus
  deriving DecidableEq

/-- Prime -1 Soundness Theorem: Untrusted proposals carry zero execution authority -/
def isAdmitted (p : CandidatePacket) : Prop :=
  p.status = ProposalStatus.admitted

theorem untrusted_proposal_not_admitted (p : CandidatePacket)
    (h : p.status = ProposalStatus.proposedOnly) :
    ¬ isAdmitted p := by
  intro h_adm
  dsimp [isAdmitted] at h_adm
  rw [h] at h_adm
  contradiction
