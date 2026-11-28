# What makes the first irreversible update unique?

**Statement**

On the supplied two-pole carrier, exchange permits two symmetry-respecting self-maps. One keeps each pole and one swaps them. Both are reversible. The archived construction then allows two copies and forgets their order. This gives three configurations: the two equal pairs $a=[0,0]$, $b=[1,1]$, and the mixed pair $m=[0,1]$. Exchange swaps $a,b$ and fixes $m$. Of its three symmetry-respecting updates, exactly one loses information. It sends everything to $m$. The relative readout changes from equal to different when the initial configuration is a diagonal. [Original construction and source attribution](../../z_jhc/fugu.md) · [Historical Lean proof](../../z_jhc/pfp_classical_computation/lean4/WitnessedInternalTransition.lean)

The local theorem identifies the role of **coverage**. Enlarge that carrier by any type $E$ of additional configurations on which exchange acts as an involution. Among all self-maps commuting with exchange, the constant reset to $m$ is the only non-injective update **if and only if $E$ is empty**. This conclusion covers infinitely many extra configurations as well. [Local Lean theorem](../lean/ComputationReview/TransitionCoverage.lean)

**Holds On (Terms)**

The occupied presentation supplies the exchanged pair, one fixed mixed configuration and the division of the carrier into those three positions and the extra part. The theorem quantifies over all endomorphisms commuting with the given action. A program that restricts the allowed updates to a specified instruction set has a different comparison class. Distinguishing the equal and mixed *reports* takes a data-level comparison on the original two-pole carrier in the archived construction. A supplied initial state and a performed update remain separate terms. [Canonical U0 bridge and readout](reader_sources.md) · [Atlas packet](../from_u0_to_computation/packets/from_u0_to_computation_packet.json)

**Discharges / Extends**

If the three positions cover the carrier, an equivariant map must send $m$ to a fixed point. Only $m$ qualifies. The image of $a$ then determines that of $b$. There are three possibilities for the map: identity, exchange and reset. If there is an extra configuration, the two updates below are both equivariant, idempotent and non-injective. They agree at every point of the original witness.

| Input | Reset everything | Reset the two poles |
| --- | --- | --- |
| $a$ or $b$ | $m$ | $m$ |
| $m$ | $m$ | $m$ |
| An extra configuration $e$ | $m$ | $e$ |

On finite carriers there is an independent count. If the exchange has $p$ two-cycles, $f$ fixed points, and $n=2p+f$, the number of commuting self-maps is $n^p f^f$, with an empty product equal to one. Each two-cycle chooses any image for one end, and each fixed point chooses a fixed image. The commuting permutations number $2^p p! f!$ since they permute the two-cycles, choose their orientations, and permute the fixed points. Subtraction gives the number of irreversible updates. Rust enumerates the actual maps for every cycle type on one through six configurations. These are finite counts under a named symmetry. [Independent Rust enumeration](../rust/src/transition_coverage.rs)

| Configuration model | Commuting maps | Non-injective | What the observed change establishes |
| --- | ---: | ---: | --- |
| Two poles exchanged | 2 | 0 | A swap-invariant unary readout is constant. |
| Two poles and one fixed mixed state | 3 | 1 | The observed irreversible update is unique on these terms. |
| The same three plus another fixed state | 16 | 12 | Both updates in the table reproduce the original observation. |
| Four ordered pairs, exchange acting in two two-cycles | 16 | 8 | The two off-diagonal states give the same relative readout, while exchange still distinguishes their roles. |

**Counterexamples / Excluded Scope**

countermodel: In the ordered-pair fixture the states are $aa,bb,ab,ba$. The two mixed states are exchanged. The map $aa\mapsto ab$, $bb\mapsto ba$ fixes the two mixed states. It changes the reported equality under a symmetry-respecting update. No point in this carrier is fixed by exchange, so the singleton native unordered occurrence has no equivariant embedding into it.

obstructs: An accepted change from equal to different, with post-state in a symmetry-closed subset, does not imply that subset realizes the singleton mixed configuration of the unordered construction. The archived four-state test explicitly describes its subset as a double cover. This distinction is present in the checked models even though their observations of one update agree. [Dated four-state test](https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/experiments/z_jhc/pfp_classical_computation/tests/test_pfp_classical_computation.py#L880) · [One-step checker](../../z_jhc/pfp_classical_computation/pfp_cc/transition_verifier.py)

The three-state fixture licenses L1 (a supplied finite computation), L2 (its change survives exchange) and L4 (uniqueness on the supplied terms). L3, construction of the operational terms from bare U0, and L5, a programmable computer, remain open. The historical code checks a finite table, a pole embedding and a post-state in a specified closed set. The explanatory strings attached to additional terms identify proposed connections. The mathematical proof of the singleton mixed class comes from the quotient construction. The later packet also requires the pre-state to belong to the embedded poles and the post-state to the native subset. Its archived rendered prompt used the earlier wording. The fixture’s actual before and after meet both versions.

The support bridge tracks an additional distinction. The unit weights on the two starting states sum to 2 at their common readout. After reset, counting the two histories still gives 2 although there is one final configuration. With integer weights $+1,-1$ the initial total is zero. The bridge separately proves that reversing a word while exchanging its symbols preserves the count of ordered 1-before-2 pairs. Bare symbol exchange identifies 1212 and 2121, whereas the reversal-plus-exchange convention permits their counts 3 and 1 to differ. [Historical Lean bridge](../../z_jhc/pfp_classical_computation/lean4/WitnessedTransitionSupportBridge.lean)

**Lean / Rust / Receipt Pointers**

The earlier source-bound native replay records axiom dependencies for 40 declarations in the transition module, seven in its support bridge and 12 in the canonical bridge. The source transition imports Lean Init. The support bridge also imports the transition and the classical computation module. The new local theorem uses the implicit Lean core and takes the exchange on extra configurations as data. The Rust tests use the standard library. The receipt lists the actual axiom dependencies for each checked local theorem. [Earlier kernel replay](witnessed_latch_evidence.json) · [New receipt](transition_coverage.json)

### Reading coverage and version corrections

The frozen `experiments/z_jhc` inventory covers 406 files, including 20 added paths in the dated supplement. All 397 text files and nine compiled Python files have a completed review. The supplement also gives newer bytes for 26 existing paths. Each version was compared with the already-read earlier file, retaining the original identity. The version rows contain a separate assessment, the full newer line range, revision and blob. The 26 comparisons do not increase the 406-file total. [Version ledger](../sources/2026-11-27-supplement.json)

- The five updated readers add 273 published source pointers across 307 entries. The directory-based reconciliation supplies the remaining 34 and corrects the one pointer targeting a different ledger. The updated D reader also makes 43 dependency lines point to pinned sources. Its closing “only if” still reverses the word-reachability implication. Reader E clarifies the finite deterministic, symmetry-preserving comparison class. [Source map](reader_source_evidence.json) · [Word-level correction](catalog_projection.md)
- The revised editor collation and binary account require a *covering* two-slot carrier, decidable equality and a chosen point for the coordinate map to Bool. The revised classical computation account also names the clean-tape machine cost construction. Its rank 20 still asks about completeness of independent interchanges for arbitrary same-endpoint paths, and rank 25 still asks for a boundary support codec with both round trips. These statements apply at the cited version. [Dated computation account](https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/experiments/z_jhc/what_is_a_classical_computation.md)
- The PR 587 revalidation lists six source digests. Three match the original inventory bytes, and all six match the later Git snapshot. The later package’s receipt binds the checker identity together with the verdict and reported transition metadata. A fixture named `fx_wit_fugu_construction` contains the construction attributed to the Fugu account. Its own provider metadata says `sanitized-fixture` and the requested model is an OpenAI model. It supplies an offline test case. Live model authorship cannot be inferred from its directory name. [Dated fixture comparison](https://github.com/dbccpage/omega_codex/blob/bf95a156dba2ba3562804493cdadbfbf789a7317/experiments/z_jhc/pfp_classical_computation/evidence/pr587_fixture_revalidation.json)

AuthorityEffect None.
