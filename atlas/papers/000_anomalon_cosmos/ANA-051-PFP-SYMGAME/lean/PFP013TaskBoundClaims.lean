import Aleph.«0.8.6.0.0.ProposalFidelityCore»
import Aleph.«0.8.6.0.2.DetectorCustody»

/-!
# PFP 013 — TaskBoundClaims
Source: `ANA-050-PFP/013_pfp_task_bound_claims_and_hallucination_control/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: 1f2368f5a5a66ba0b526f99d574eb83f4baf39d2
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

PFP023-01–04: retain all checked claim indices plus actual task/witness/checker binding through existing owners; use exact two-solution source countermodel. Additional proved implications are allowed, not assumed impossible.

Retained obligations / evidence (not implied by the Lean fragment):
Source quote binding, outer exchange controls, parsing and concrete replays remain source implementation evidence. No arbitrary natural-language truth or global hallucination-elimination theorem.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.checked_scope_sound
#check Aleph.Discovery.Pfp.receipt_acceptance_sound
#check Aleph.Discovery.Pfp.scope_does_not_extend
#check Aleph.Discovery.Pfp.empty_receipt_establishes_nothing
#check Aleph.Discovery.Pfp.bound_accept_sound
#check Aleph.Discovery.Pfp.bound_accept_wrong_task
#check Aleph.Discovery.Pfp.bound_accept_wrong_witness
#check Aleph.Discovery.Pfp.bound_accept_wrong_checker
#check Aleph.Discovery.Pfp.bound_accept_outside_scope

namespace PFPReview.F013

/-- §3: the actual two-bit equation, not an arbitrary True/False predicate.
A checked witness proves satisfaction but not a universal uniqueness claim. -/
def solves (w : Bool × Bool) : Prop := w.1 ≠ w.2

theorem correct_witness : solves (true,false) := by simp [solves]
theorem second_solution : solves (false,true) := by simp [solves]

theorem valid_witness_not_universal :
    solves (true,false) ∧ ¬ (∀ w, solves w → w.1 = true) := by
  refine ⟨correct_witness,?_⟩
  intro h
  have he := h (false,true) second_solution
  cases he

/-- §4: checked implications can explicitly transport claims; no
independence assertion about arbitrary mathematical predicates. -/
theorem explicit_transport {J : Type} (claim : J → Prop)
    (checked : List J) (h : ∀ j ∈ checked, claim j)
    (k i : J) (hi : i ∈ checked) (transport : claim i → claim k) :
    claim k := transport (h i hi)

/-- An unrelated quote can be false with the exact same task witness;
checking a quote needs a separately bound source/interval relation. -/
theorem separate_source_obligation :
    ∃ (quote : Bool × Bool → Prop) (w : Bool × Bool), solves w ∧ ¬ quote w :=
  ⟨fun _ => False,(true,false),correct_witness,id⟩

end PFPReview.F013
