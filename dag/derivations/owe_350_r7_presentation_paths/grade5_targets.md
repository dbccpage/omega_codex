# OWE-350 · Grade 5 acceptance tests

The numbers retain the campaign’s original priorities. The [node report](campaign.md) records the scoped findings. [All five owners](../integration/grade5_directed_search/README.md#ranked-acceptance-tests)

## Rank 3

Freeze one earlier R7 rule family and a denotation for its words. For each eligible primitive derive its action on the denoted presentation. Challenge the assignment with the accepted one-token loop, which permits both the identity and the flip on the supplied terms.

[Checked result and remaining terms](../integration/grade5_directed_search/thirteen_targets.md)

## Rank 7

Relate actual native certificate equalities to the finite swap-word equations. Check whether each permitted local equation lifts to native certificates and whether native equality preserves the decoded map. Include a noncommuting pair to detect reversed composition.

[Checked result and remaining terms](../integration/grade5_directed_search/thirteen_targets.md)

## Rank 13

Compare the encoding domain with the set-valued presentation in the Agda owner. Extend both round trips to a specifically supported wider class, or exhibit a presentation the proposed encoding cannot represent. State where enumeration or decidability enters.

[Checked result and remaining terms](../integration/grade5_directed_search/thirteen_targets.md)

## Rank 15

**Can two independent native rewrites change order?** Start with DER-702's actual rule `12 → 21` and the word `1212`. The redexes start at offsets 0 and 2. [Move checker](../../../fm/lean/Math/Computation/ReachCertificate.lean) · [Native action](native_boundary.md)

**Acceptance test.** Replay both two-move certificates to `2121` in DER-14901. Generalize the interchange to disjoint occurrences of this rule in context, and show that both routes transport the same named marks. Reject a replay with a stale or invalid offset. Record exactly which judgment compares the two routes.

**Checked outcome.** Both disjoint rewrite orders take 1212 to 2121. The native checks reached acceptance in 969 and 971 rewrites. Repeating offset 0 reached refusal in 518. Interchanging disjoint occurrences in any context preserves the named-mark transport.

**First outstanding term.** A native equality on the move lists with the required scope. [Certificates and contextual proof](disjoint_interchange.md)

## Rank 20

**Do disjoint interchanges account for all histories of the fixed swap?** Use the local diamond from rank 15. Track successive occurrences of each symbol in a finite binary word so repeated symbols can be followed unambiguously. [Native rules and finite equations](native_boundary.md)

**Acceptance test.** For two accepted paths with the same endpoints, try to normalize their lists of crossings by adjacent interchanges of independent moves. Prove completeness for this directed rule, or give an accepted pair and an invariant separating their interchange classes. Distinguish the proposed interchange relation from the equality the native checker actually implements.

[Checked result and remaining terms](../integration/grade5_directed_search/final_targets.md)

## Rank 25

**Which automorphisms on the infinite wire carrier can a finite wire represent?** Restrict the existing `pairAction` to flips with an explicit finite list of supporting words. [Wire decoder and diagonal](../../../fm/lean/Math/Computation/R7NativeBoundary.lean)

**Acceptance test.** Encode support words with unambiguous boundaries. Decode a list by the parity of each word's occurrences. Prove both round trips on canonical sorted, duplicate-free supports, and that normalizing an arbitrary encoded list preserves its action. A pair of duplicate flips must cancel. Test an everywhere-flip as an action outside this class.

[Checked result and remaining terms](../integration/grade5_directed_search/final_targets.md)
