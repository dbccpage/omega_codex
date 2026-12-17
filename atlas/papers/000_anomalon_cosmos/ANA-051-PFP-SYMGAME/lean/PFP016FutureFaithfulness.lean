import Aleph.«0.2.3.1.5.FutureFaithfulCompression»

/-!
# PFP 016 — FutureFaithfulness
Source: `ANA-050-PFP/016_pfp_future_faithful_compression_and_cost/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: deb2a95a13f2f4288ae52f2b81fa59ff83607a79
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

Exact quotient type, rational enabled costs, descending and reflecting operations, protected words, coarsest stable profile and refinement are already stronger in canonical owner. New disabled-cost regression prevents the mistaken strengthening in PR 1494. Section 3 numeric split ceiling is explicitly conditioned.

Retained obligations / evidence (not implied by the Lean fragment):
Finite termination of the concrete splitting algorithm and minimum among simple paths require finite-state enumeration and positive enabled costs; existing stabilized refinement and profile coarseness are referenced, not substituted by identity quotient. Preserve executable refinement evidence and bounded-context NOT_RUN claims.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.Stable
#check Aleph.Discovery.Pfp.Descends
#check Aleph.Discovery.Pfp.stable_of_descends
#check Aleph.Discovery.Pfp.descends_of_stable_with_section
#check Aleph.Discovery.Pfp.descends_unique_on_image
#check Aleph.Discovery.Pfp.stable_word
#check Aleph.Discovery.Pfp.stable_resolution_costs
#check Aleph.Discovery.Pfp.futureEq_iff_all_horizons
#check Aleph.Discovery.Pfp.profile_faithful
#check Aleph.Discovery.Pfp.profile_coarsest
#check Aleph.Discovery.Pfp.coarsest_kernel_unique
#check Aleph.Discovery.Pfp.refineStep_refines
#check Aleph.Discovery.Pfp.faithful_refines_refineReport
#check Aleph.Discovery.Pfp.stabilized_refineReport_stable
#check Aleph.Discovery.Pfp.stabilized_refineReport_coarsest
#check Aleph.Discovery.Pfp.output_only_not_faithful
#check Aleph.Discovery.Pfp.enablement_not_faithful
#check Aleph.Discovery.Pfp.fewest_operations_not_cheapest

namespace PFPReview.F016

open Aleph.Discovery.Pfp

/-- Regression for Muse's over-strong stability definition: two states
have different stored costs, but neither enables the action. Their
quotient is legitimate under the paper's enabled-cost-only criterion. -/
def disabledTable : FutureTable Bool Unit Bool where
  label := fun _ => false
  step := fun _ _ => none
  cost := fun _ x => if x then 1 else 2

theorem disabled_cost_does_not_refine :
    Stable disabledTable (fun _ => ()) := by
  intro x y _
  refine ⟨rfl,fun a => ⟨rfl,?_⟩⟩
  intro hx
  simp [disabledTable] at hx

theorem disabled_costs_can_differ :
    disabledTable.cost () true ≠ disabledTable.cost () false := by decide

/-- §3: numeric bound on proper splits of a nonempty finite state set.
A finite coverage/partition proof must establish the increment and upper
bound; this lemma does not claim the refinement algorithm was executed. -/
theorem proper_split_ceiling (n initial proper : Nat)
    (hinit : 1 ≤ initial) (hcap : initial + proper ≤ n) :
    proper ≤ n - 1 := by omega

end PFPReview.F016
