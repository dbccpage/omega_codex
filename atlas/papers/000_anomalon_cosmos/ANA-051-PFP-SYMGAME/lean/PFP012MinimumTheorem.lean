import Aleph.«1.1.0.0.141.ProposalAdmissionBridge»
import Aleph.«0.8.6.0.0.ProposalFidelityCore»

/-!
# PFP 012 — MinimumTheorem
Source: `ANA-050-PFP/012_pfp_the_minimum_theorem/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: fb87b53cd3edee832f94744fab09c211c871a39d
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

CLAIM-PFP-009–011: exact factorization on the attained report image: canonical theorem with supplied representative; source three-object example and new-query obstruction. Heterogeneous partial pipeline preserves the actual protected query values. Host acceptance remains conditional on bound sound checker and separate authority.

Retained obligations / evidence (not implied by the Lean fragment):
CLAIM-PFP-001–008,012: F01–F06 host blockers, demo receipts, mutation targets and million-test campaign are not proved by arithmetic. Coarsest partition cardinal bound |Q(X)| and strict splitting iteration require finite enumeration/partition construction (only arithmetic bound here). Preserve source and tests.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check WitnessedDifference.ProposalAdmissionBridge.factorization_iff_fiber_constancy
#check WitnessedDifference.ProposalAdmissionBridge.equal_report_opposite_decision_no_decoder
#check WitnessedDifference.ProposalAdmissionBridge.postprocessing_cannot_restore_decision
#check Aleph.Discovery.Pfp.run_preserves
#check Aleph.Discovery.Pfp.host_acceptance_sound
#check Aleph.Discovery.Pfp.clean_scan_iff_preserves
#check Aleph.Discovery.Pfp.no_authorization_decoder

namespace PFPReview.F012

/-- §3A: exact finite example with three source objects and two attained
codes. The decoder preserves the declared binary query, not byte identity. -/
inductive Source where | a | b | c
deriving DecidableEq

def report : Source → Bool
  | .a | .b => false
  | .c => true

def query : Source → Nat
  | .a | .b => 0
  | .c => 1

def recover : Bool → Nat
  | false => 0
  | true => 1

theorem old_query_preserved (x : Source) : recover (report x) = query x := by
  cases x <;> rfl

theorem identity_not_preserved :
    ¬ ∃ d : Bool → Source, ∀ x, d (report x) = x := by
  rintro ⟨d,h⟩
  have ha := h .a
  have hb := h .b
  change d false = Source.a at ha
  change d false = Source.b at hb
  exact Source.noConfusion (ha.symm.trans hb)

/-- A new protected query splits the previously adequate report fibre. -/
def isA : Source → Bool
  | .a => true
  | _ => false

theorem new_query_requires_refinement :
    ¬ ∃ d : Bool → Bool, ∀ x, d (report x) = isA x := by
  rintro ⟨d,h⟩
  have ha := h .a
  have hb := h .b
  change d false = true at ha
  change d false = false at hb
  exact Bool.noConfusion (ha.symm.trans hb)

/-- §3A: on a fixed finite carrier, every strict split increases block
count by at least one. Explicit upper bound, not a budget for model calls. -/
theorem split_budget (size blocks strictSplits : Nat)
    (h : blocks + strictSplits ≤ size) : strictSplits ≤ size - blocks := by omega

/-- §3B: heterogeneous path composition with protected observations on
each carrier; failure never becomes success by projection. -/
def preserves {X Y Q : Type} (f : X → Option Y) (qx : X → Q) (qy : Y → Q) : Prop :=
  ∀ x y, f x = some y → qy y = qx x

theorem heterogeneous_compose {X Y Z Q : Type}
    (f : X → Option Y) (g : Y → Option Z)
    (qx : X → Q) (qy : Y → Q) (qz : Z → Q)
    (hf : preserves f qx qy) (hg : preserves g qy qz) :
    preserves (fun x => (f x).bind g) qx qz := by
  intro x z hz
  cases he : f x with
  | none => simp [he] at hz
  | some y =>
    have h : g y = some z := by simpa [he] using hz
    exact (hg y z h).trans (hf x y he)

end PFPReview.F012
