import Aleph.«0.8.6.0.1.ReentryScopeFuel»
import Aleph.«0.8.6.0.2.DetectorCustody»
import Aleph.«0.2.3.1.5.FutureFaithfulCompression»

/-!
# PFP 019 — HarnessEvolution
Source: `ANA-050-PFP/019_pfp_evidence_bound_harness_evolution/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: 76858077aa7ed4ad0903a29f7f7347262cb0a5c9
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

§§3–7: exact frozen campaign key, fresh confirmation separate from held-out, no family regression guard and shared budget allocation. Uses existing formal scope/budget operators. Source mechanisms remain attributed to their actual owners.

Retained obligations / evidence (not implied by the Lean fragment):
All original ledger rows remain source evidence. The UCB/softmax policy, bounded public projection, archive replay, SQLite concurrency, rootless Linux containment, exact paired tests/Holm, ablations and ignition are not proved by the finite abstract guard. Live campaign NOT_RUN; no measured transfer or self-improvement.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.continues_trans
#check Aleph.Discovery.Pfp.continues_within_budget
#check Aleph.Discovery.Pfp.budget_reset_rejected
#check Aleph.Discovery.Pfp.fuel_reset_rejected
#check Aleph.Discovery.Pfp.bound_accept_wrong_task
#check Aleph.Discovery.Pfp.bound_accept_wrong_checker
#check Aleph.Discovery.Pfp.profile_coarsest
#check Aleph.Discovery.Pfp.horizonEq_mono

namespace PFPReview.F019

/-- §§3,5: a candidate/evaluation is bound to frozen task partition and
checker/policy/source/budget identities. Abstract exact identity,
not cryptographic authenticity. -/
structure CampaignKey where
  source : Nat
  checker : Nat
  tasks : Nat
  policy : Nat
  budget : Nat
deriving DecidableEq

structure Evaluation where
  context : CampaignKey
  candidate : Nat
  exactScores : Nat → Nat

def SameCampaign (e f : Evaluation) : Prop := e.context = f.context

/-- Source replacement requires confirmation and no family regression.
A public score alone never decides a private-confirmed replacement. -/
def Replacement (old new : Evaluation) (confirmed : Prop) : Prop :=
  SameCampaign old new ∧ confirmed ∧
  ∀ family, old.exactScores family ≤ new.exactScores family

theorem regression_blocks_replacement (old new : Evaluation) (C : Prop)
    (f : Nat) (h : new.exactScores f < old.exactScores f) :
    ¬ Replacement old new C := by
  intro hr
  exact Nat.not_le_of_gt h (hr.2.2 f)

theorem changed_protocol_blocks_replacement (old new : Evaluation) (C : Prop)
    (h : old.context ≠ new.context) : ¬ Replacement old new C :=
  fun hr => h hr.1

def HeldOut {T : Type} (search confirmation transfer : List T) : Prop :=
  ∀ t ∈ transfer, t ∉ search ∧ t ∉ confirmation

theorem confirmation_is_not_heldout {T : Type} (s c t : List T)
    (x : T) (hc : x ∈ c) (ht : x ∈ t) : ¬ HeldOut s c t :=
  fun h => (h x ht).2 hc

/-- §6: USD caps expressed as exact cents, including infrastructure reserve.
This proves allocation arithmetic, not actual persistent accounting. -/
def capsInCents : List Nat := [200,1600,1000,600,400,200]
theorem campaign_cap : capsInCents.sum = 4000 := rfl

theorem shared_restart_budget (budget used reservation : Nat)
    (h : used + reservation ≤ budget) : reservation ≤ budget - used := by omega

end PFPReview.F019
