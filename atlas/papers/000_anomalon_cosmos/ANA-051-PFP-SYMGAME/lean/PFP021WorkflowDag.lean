import Aleph.«0.8.6.1.1.ChannelsFrontier»
import Aleph.«0.8.6.0.0.ProposalFidelityCore»
import Aleph.«0.8.6.0.1.ReentryScopeFuel»

/-!
# PFP 021 — WorkflowDag
Source: `ANA-050-PFP/021_pfp_workflow_dag_process_and_mathematics/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: 65cdd9e8c4d4f39937a94b900ac71cfb103c3f59
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

Source common structure: arbitrary nonempty dependency cycles ruled out by a rank (rank supplied); WF1/WF2 actual typed check and slot coverage; WF3–5 and later compositions rely on independent exact gate, budget and frozen evidence, not narration. Use existing trace and scope theorems.

Retained obligations / evidence (not implied by the Lean fragment):
Original WF1–49 workflow DAG, every node/dependency, implementation status, pilot IDs and seat counts remain in source paper and workflow estate. The rank proof is conditional and does not check actual graph bytes. Keep exact individual source dispositions for all 49, never declare later families executed on the basis of this file. No live execution claimed.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.dependency_precedes
#check Aleph.Discovery.Pfp.ranked_no_two_cycle
#check Aleph.Discovery.Pfp.self_loop_unranked
#check Aleph.Discovery.Pfp.traceOk_iff
#check Aleph.Discovery.Pfp.skip_refused
#check Aleph.Discovery.Pfp.reorder_refused
#check Aleph.Discovery.Pfp.extra_stage_refused
#check Aleph.Discovery.Pfp.done_stays_done
#check Aleph.Discovery.Pfp.refused_absorbing
#check Aleph.Discovery.Pfp.completion_not_authority
#check Aleph.Discovery.Pfp.design_not_execution
#check Aleph.Discovery.Pfp.receipt_acceptance_sound
#check Aleph.Discovery.Pfp.operations_le_budget_div

namespace PFPReview.F021

/-- §1. A finite dependency chain uses the same graph/rank definition
at every step. Prove strictly increasing rank for arbitrary length,
rather than just exclude loops of length one or two. -/
inductive Chain {V : Type} (edges : List (V × V)) : V → V → Prop where
  | edge {u v} (h : (u,v) ∈ edges) : Chain edges u v
  | extend {u v w} (prior : Chain edges u v)
      (h : (v,w) ∈ edges) : Chain edges u w

theorem rank_increases {V : Type} (edges : List (V × V)) (rank : V → Nat)
    (hr : ∀ e ∈ edges, rank e.1 < rank e.2) {u v : V}
    (h : Chain edges u v) : rank u < rank v := by
  induction h with
  | edge he => exact hr _ he
  | extend prior he ih => exact Nat.lt_trans ih (hr _ he)

theorem ranked_no_nonempty_cycle {V : Type} (edges : List (V × V))
    (rank : V → Nat) (hr : ∀ e ∈ edges, rank e.1 < rank e.2) (u : V) :
    ¬ Chain edges u u := by
  intro h
  exact (Nat.lt_irrefl _) (rank_increases edges rank hr h)

/-- WF1: typed answer acceptance recomputes the host value. -/
def typedAnswer {A : Type} [DecidableEq A] (expected : A) (reply : Option A) : Bool :=
  match reply with
  | none => false
  | some value => decide (value = expected)

theorem wf1_accept_iff {A : Type} [DecidableEq A] (expected : A) (reply : Option A) :
    typedAnswer expected reply = true ↔ reply = some expected := by
  cases reply with
  | none => simp [typedAnswer]
  | some value => simp [typedAnswer]

/-- WF2: every slot must be explicitly answered or explicitly absent.
Missing is an outer none, not a value or an explicit absence. -/
inductive Slot (A : Type) where
  | value (x : A)
  | absent

def SlotsCovered {K A : Type} (required : List K) (f : K → Option (Slot A)) : Prop :=
  ∀ k ∈ required, ∃ slot, f k = some slot

theorem wf2_missing_slot_refused {K A : Type} (required : List K)
    (f : K → Option (Slot A)) (k : K)
    (h : k ∈ required) (hm : f k = none) : ¬ SlotsCovered required f := by
  intro hc
  obtain ⟨s,hs⟩ := hc k h
  rw [hm] at hs
  cases hs

end PFPReview.F021
