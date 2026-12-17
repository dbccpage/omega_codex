import Aleph.«0.8.6.0.2.DetectorCustody»
import Aleph.«0.4.1.13.4.FiniteObstruction»

/-!
# PFP 004 — EvidenceCustody
Source: `ANA-050-PFP/004_pfp_native_verification_and_evidence_custody/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: eff5c887d4c64e724ac8fb6710ac0f6cc6226504
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

P4-12 weighted repair and P4-13 custody limits use canonical exact results; P4-15 and P4-17 add a formal refusal/no-fallback boundary. Actual Rust/Python host remains external.

Retained obligations / evidence (not implied by the Lean fragment):
P4-01–11,14–18 include interface inventory, exact four-vertex fixture (7,12 → 0,0) with admission refused, hashes, native tests, bounds, and legacy package census. Keep original lean4 sources IdentityTypes, SnTower, SparseLanding, SparseLandingGeneral, Topology50, TotalUnimodularity and axiom reports; reconcile their entire legacy declaration census separately, not infer from these imports.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.verifyBound_iff
#check Aleph.Discovery.Pfp.bound_receipt_replay_refused
#check Aleph.Discovery.Pfp.bound_accept_wrong_task
#check Aleph.Discovery.Pfp.bound_accept_wrong_witness
#check Aleph.Discovery.Pfp.bound_accept_wrong_checker
#check Aleph.Discovery.Pfp.bound_accept_outside_scope
#check Aleph.Discovery.Pfp.chainValidFor_binds
#check Aleph.Discovery.Pfp.artifact_tamper_detected
#check Aleph.Discovery.Pfp.scope_tamper_detected
#check Aleph.Discovery.Pfp.drop_head_detected
#check Aleph.Discovery.Pfp.anchored_check_refuses_rehash
#check Aleph.Discovery.Pfp.subset_verify_blind
#check Aleph.Discovery.Pfp.digest_not_producer
#check Aleph.Discovery.Pfp.cycle_lower_bound
#check Aleph.Discovery.Pfp.cycle_attainment
#check Aleph.Discovery.Pfp.tri_unique_cheapest_forces
-- External reference only: WitnessedDifference.ReceiptAdmission.check_indexed_iff_licensed (unresolved legacy imports).

namespace PFPReview.F004

/-- Paper §4. A digest check is a statement about a supplied encoding and
hash. It cannot distinguish two producers who emit identical bytes. -/
theorem digest_not_sender {Sender Bytes Digest : Type}
    (bytes : Sender → Bytes) (hash : Bytes → Digest)
    (a b : Sender) (hbytes : bytes a = bytes b) (hne : a ≠ b) :
    ¬ ∃ who : Digest → Sender, ∀ s, who (hash (bytes s)) = s := by
  rintro ⟨who, hw⟩
  apply hne
  rw [← hw a, ← hw b, hbytes]

/-- §5: availability and native success are different constructors. A
configured native refusal never selects the offline calculation. -/
def resolve {A E : Type} (native : Option (Except E A))
    (offline : Except E A) : Except E A :=
  match native with
  | none => offline
  | some result => result

theorem native_refusal_preserved {A E : Type} (e : E) (offline : Except E A) :
    resolve (some (.error e)) offline = .error e := rfl

theorem offline_only_when_unavailable {A E : Type} (offline : Except E A) :
    resolve none offline = offline := rfl

/-- A complete relational CUT supplies each declared edge, not a default. -/
def Complete {E : Type} (declared : List E) (proposal : E → Option Int) : Prop :=
  ∀ e ∈ declared, ∃ v, proposal e = some v

theorem omitted_edge_not_complete {E : Type} (declared : List E)
    (proposal : E → Option Int) (e : E) (he : e ∈ declared)
    (hm : proposal e = none) : ¬ Complete declared proposal := by
  intro h
  obtain ⟨v, hv⟩ := h e he
  rw [hm] at hv
  cases hv

end PFPReview.F004
