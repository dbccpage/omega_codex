import Aleph.«0.8.6.1.1.ChannelsFrontier»

/-!
# PFP 020 — BraidFrontier
Source: `ANA-050-PFP/020_pfp_frontier_research/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: c9afe923e1bdb5958d110dbad96f4f849519c8f3
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

PFP20-01,04 and identity-prefix action/defect/verdict from canonical channel module; actual inverse assumption proves no action change. Table 1 exact fraction correction is integer arithmetic; no measured live result inferred.

Retained obligations / evidence (not implied by the Lean fragment):
PFP20-02–03,05–12: SO(4N) orthogonality, det +1, exact rational matrix commutation defects, 16-mode routing/target equivalence, 120 noise couplings and train/held-out cross validation need original matrix checker and retained run bytes. Do not treat tolerance arithmetic as matrix verification; no physical implementation, model advantage or mitigation by identity prefix.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.evalWord_append
#check Aleph.Discovery.Pfp.identity_prefix_action
#check Aleph.Discovery.Pfp.identity_prefix_defect
#check Aleph.Discovery.Pfp.non_inverse_prefix_changes_action
#check Aleph.Discovery.Pfp.identity_prefix_verdict
#check Aleph.Discovery.Pfp.tolerance_boundary_accepts
#check Aleph.Discovery.Pfp.tolerance_excess_refuses
#check Aleph.Discovery.Pfp.mode_dimension_positive
-- External reference only: Aleph.Discovery.Pfp.skew_commutator_2x2 (Diagnostics fails under v4.33.0).

namespace PFPReview.F020

/-- Source §§1–4: a gate followed by its actual inverse has precisely the
same action as no prefix, for every input state. No empirical mitigation. -/
theorem inverse_pair_prefix {X : Type} (gate inverse tail : X → X)
    (hinv : ∀ x, inverse (gate x) = x) (x : X) :
    tail (inverse (gate x)) = tail x := congrArg tail (hinv x)

theorem inverse_pair_same_defect {X D : Type} (gate inverse tail : X → X)
    (defect : X → D) (hinv : ∀ x, inverse (gate x) = x) (x : X) :
    defect (tail (inverse (gate x))) = defect (tail x) := by rw [hinv]

/-- Table 1: four rounds. Counts 2/3 and 1/3 cannot arise as a
single four-case acceptance fraction. -/
theorem two_thirds_not_four_round_rate (a : Nat) : 3*a ≠ 8 := by omega
theorem one_third_not_four_round_rate (a : Nat) : 3*a ≠ 4 := by omega

/-- Source exact fractions: common denominator 1200.
23/1200 < 7/200 since 7/200 = 42/1200.
These are retained reported values, NOT recomputed matrix defects. -/
theorem reported_means_distinct : (23 : Nat) < 7*6 := by decide

/-- With 16 modes, the number of unordered distinct mode pairs is 120. -/
theorem pair_count_16 : (16*15)/2 = (120 : Nat) := by decide

end PFPReview.F020
