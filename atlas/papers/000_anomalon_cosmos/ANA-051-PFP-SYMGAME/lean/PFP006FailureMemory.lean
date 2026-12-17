import Aleph.«0.8.6.0.2.DetectorCustody»
import Aleph.«0.8.6.0.1.ReentryScopeFuel»
import Aleph.«1.1.0.0.10.DetectorAdmissionLemmas»

/-!
# PFP 006 — FailureMemory
Source: `ANA-050-PFP/006_pfp_epistemic_immune_system_and_cemetery_dag_mining/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: fb142b867a8f691c94466da29e221bbfc83efae0
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

P6-01–05,16,20–22: distinguish count/head anchor, self-consistency and authenticity; use canonical custody proofs. P6-11 and P6-25: exact threshold and unit-size cumulative rewrite model. P6-13 scope transfer uses canonical rejection theorem.

Retained obligations / evidence (not implied by the Lean fragment):
P6-06–10,12–15,17–24,26 record real persistence, normalization, decay, catalog and controls; the decay law needs its actual exponential model, not an invented discrete replacement. Keep source evidence and implementation. No live verification or active detector authority.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.chainValidFor_binds
#check Aleph.Discovery.Pfp.rechain_valid
#check Aleph.Discovery.Pfp.anchored_check_refuses_rehash
#check Aleph.Discovery.Pfp.collision_tamper_undetectable
#check Aleph.Discovery.Pfp.drop_head_detected
#check Aleph.Discovery.Pfp.antibody_transfer_counterexample
#check Aleph.Discovery.Pfp.rejection_valid_target
#check WitnessedDifference.DetectorAdmissionLemmas.sound_all_iff
#check WitnessedDifference.DetectorAdmissionLemmas.both_all_iff

namespace PFPReview.F006

/-- §5. An independent count/head anchor authenticates only what its
comparison and digest hypothesis bind. Dropping any entry changes count. -/
structure Anchor where
  count : Nat
  head : Nat
deriving DecidableEq

def Matches (expected actual : Anchor) : Prop :=
  expected.count = actual.count ∧ expected.head = actual.head

theorem truncation_detected (expected actual : Anchor)
    (h : actual.count < expected.count) : ¬ Matches expected actual := by
  intro hm
  have := hm.1
  omega

/-- Simultaneously rewriting the local header can satisfy local comparison,
but not the retained count. -/
theorem local_rewrite_not_anchor (old updated : Anchor)
    (h : updated.count < old.count) :
    Matches updated updated ∧ ¬ Matches old updated :=
  ⟨⟨rfl, rfl⟩, truncation_detected old updated h⟩

/-- P6-11: toxicity threshold 1/5, exact integer comparison; the empty
denominator convention yields no positive trigger. -/
def toxic (hits trials : Nat) : Bool :=
  decide (0 < trials ∧ trials ≤ 5 * hits)

theorem toxicity_boundary : toxic 1 5 = true := by decide
theorem toxicity_below : toxic 1 6 = false := by decide
theorem no_trials_no_trigger (hits : Nat) : toxic hits 0 = false := by simp [toxic]

/-- P6-25: total entry writes when rewriting full history after each
append (unit-size entries, starting empty). -/
def rewriteWork : Nat → Nat
  | 0 => 0
  | n + 1 => rewriteWork n + (n + 1)

theorem rewriteWork_double (n : Nat) : 2 * rewriteWork n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_add n n 1, Nat.mul_one] at ih
    simp only [rewriteWork, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

end PFPReview.F006
