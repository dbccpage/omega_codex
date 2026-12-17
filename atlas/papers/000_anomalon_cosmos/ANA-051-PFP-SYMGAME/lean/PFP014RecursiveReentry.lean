import Aleph.«0.8.6.0.1.ReentryScopeFuel»
import Aleph.«0.8.6.0.0.ProposalFidelityCore»

/-!
# PFP 014 — RecursiveReentry
Source: `ANA-050-PFP/014_pfp_recursive_reentry_and_evidence_scope/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: bc3a4e5ee255073c5a1f64b4a14a8f701ba09da5
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

Paper 014 §§1–4: stronger existing dependent-level decoding, coverage and recovery plus explicit typed edge composition. Shared fuel and changed-assumption scope remain separate. Antibody transfer uses the source countermodel in canonical owner.

Retained obligations / evidence (not implied by the Lean fragment):
The extra Edge structure is a supplied witness contract and does not construct a legal adapter. Original historical replay and research extension remain NOT_RUN wherever declared; no new evidence for grants, actual costs or successful provider search.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.decode_checked
#check Aleph.Discovery.Pfp.encode_covered
#check Aleph.Discovery.Pfp.decode_encode_recovery
#check Aleph.Discovery.Pfp.soundness_not_coverage
#check Aleph.Discovery.Pfp.existence_preserving_loses_witness
#check Aleph.Discovery.Pfp.antibody_transfer_counterexample
#check Aleph.Discovery.Pfp.rejection_valid_target
#check Aleph.Discovery.Pfp.length_mul_le_totalCharge
#check Aleph.Discovery.Pfp.operations_le_budget_div
#check Aleph.Discovery.Pfp.fuel_reset_launders
#check Aleph.Discovery.Pfp.continues_trans
#check Aleph.Discovery.Pfp.stale_parent_rejected
#check Aleph.Discovery.Pfp.changed_task_rejected
#check Aleph.Discovery.Pfp.changed_checker_rejected
#check Aleph.Discovery.Pfp.fuel_reset_rejected
#check Aleph.Discovery.Pfp.budget_reset_rejected
#check Aleph.Discovery.Pfp.continuation_not_budget_compliance

namespace PFPReview.F014

/-- §2, explicit incumbent re-entry. Separate backward soundness,
forward coverage and witness recovery, all at the bound task. The
imported multi-level theorems operate on these supplied obligations. -/
structure Edge (X Y : Type) (SX : X → Prop) (SY : Y → Prop) where
  backward : Y → X
  forward : X → Y
  sound : ∀ y, SY y → SX (backward y)
  covers : ∀ x, SX x → SY (forward x)
  recovery : ∀ x, SX x → backward (forward x) = x

def compose {X Y Z : Type} {SX : X → Prop} {SY : Y → Prop} {SZ : Z → Prop}
    (a : Edge X Y SX SY) (b : Edge Y Z SY SZ) : Edge X Z SX SZ where
  backward z := a.backward (b.backward z)
  forward x := b.forward (a.forward x)
  sound z hz := a.sound _ (b.sound z hz)
  covers x hx := b.covers _ (a.covers x hx)
  recovery x hx := by
    rw [b.recovery (a.forward x) (a.covers x hx)]
    exact a.recovery x hx

/-- Original shared budget, charged before and after re-entry. -/
theorem remaining_shared_budget (B prior later : Nat)
    (h : prior + later ≤ B) : later ≤ B - prior := by omega

end PFPReview.F014
