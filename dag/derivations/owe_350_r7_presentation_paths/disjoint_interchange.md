# OWE-350 · Two disjoint native swaps

Rank 15 proves a local interchange for DER-702’s rule 12 → 21. Two swaps at disjoint occurrences can execute in either order. DER-14901 accepts both move lists, and their induced isomorphisms of named marks are equal. The move lists themselves are distinct. [Lean proofs and executable guards](../../../fm/lean/math/Computation/R7DisjointInterchange.lean) · [Rank 15 task](../../../experiments/grade5_campaign/next_15_targets.md#first-five-to-start)

## The two replays

On the word 1212, each move refers to rule index 0 and to a zero-based offset in the current word. The table counts individual rewrites of DER-14901’s fixed 278-rule machine on its encoded tape. Each completed object-level certificate has two DER-702 moves. The last row fails at its second attempted move. The admissible rule list, source word and claimed target 2121 are identical in all three rows. [Move semantics](../../../fm/lean/math/Computation/ReachCertificate.lean) · [Native tape encoding, deterministic stepper and terminal soundness](../../../lean4/WitnessedDifference/ReachCheckerAsReach.lean)

| Moves (rule, offset) | Word after first move | Second move | First terminal tape | Native rewrites |
| --- | --- | --- | --- | ---: |
| [(0,0), (0,2)] | 2112 | 2121 | accept | 969 |
| [(0,2), (0,0)] | 1221 | 2121 | accept | 971 |
| [(0,0), (0,0)] | 2112 | fails at prefix 21 | refuse | 518 |

For each count, an executable guard runs the native stepper through the indicated step and checks that the preceding step has yet to reach that terminal. The source proves both terminal marks irreducible. The two acceptances and the refusal also have kernel-checked reachability proofs. The counts belong to these three tapes and this stepper. [Fixture and guards](../../../fm/lean/math/Computation/R7DisjointInterchange.lean)

## Arbitrary contexts

For any finite natural-number words P, G and S, start with P · 12 · G · 12 · S. The offsets are |P| and |P| + 2 + |G|. A step first retains its prefix, consumes 12, and replaces it with 21 ahead of the suffix. Both sides of that rule have length two, so the other selected occurrence keeps its offset. This proves both native routes to P · 21 · G · 21 · S, even when G is empty or the contexts contain additional occurrences. Reusing the left offset immediately after the left move always encounters 21 and leads to native refusal. [`at_site`, `disjoint_native` and `reused_offset_refused`](../../../fm/lean/math/Computation/R7DisjointInterchange.lean)

## What compares the routes

DER-14901 makes a separate reachability judgment for each encoded input tape. The two tapes contain different move lists because the right offset exceeds the left by at least two. To compare the routes, `disjoint_transport` uses equality of the **entire explicit presentation isomorphisms** returned by `swapTransport` and constructs a witnessed groupoid 2-path between them. This comparison uses rank 3’s named-mark denotation and its requirement that every raw paired readout stay fixed. Under those terms the isomorphism is unique. It identifies the actions of the routes even though their native execution costs differ. A native equality on certificate histories, and completeness of disjoint interchanges for those histories, remain separate questions. OWE-350 stays open. [Named-mark interpretation and uniqueness](../../../fm/lean/math/Computation/R7NativeBoundary.lean) · [Witnessed groupoid 2-paths](../../../lean4/WitnessedDifference/WitnessedIdentityGroupoid.lean)

## Verification

On source baseline `34910544`, run `lake env lean lean4/Computation/R7DisjointInterchange.lean` with pinned Lean 4.33.0 and built imports. The three executable guards passed. Of the six printed declarations, `at_site` uses only `propext`. The other five use `propext` and `Quot.sound`. [Lean module](../../../fm/lean/math/Computation/R7DisjointInterchange.lean)
