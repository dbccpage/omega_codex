# What can two edge observations tell us about a whole computation?

AuthorityEffect None

## Statement

Give four vertices independent fair bits and report 1 on an edge when its endpoints differ. Compare the path on four vertices with a triangle and a fourth, isolated vertex. Number the three edges in traversal order. Suppose the observer receives the **distribution of every pair of edge reports**. Can the observer tell whether some assignment makes all three reports 1?

| Observation over the 16 vertex assignments | Path | Triangle and isolate |
| --- | ---: | ---: |
| Counts for 00, 01, 10, 11 on any two distinct edge positions | 4, 4, 4, 4 | 4, 4, 4, 4 |
| Counts for exactly 0, 1, 2, 3 differing edges | 2, 6, 6, 2 | 4, 0, 12, 0 |
| Assignments giving 111 | 2 | 0 |

Walk along the path, starting with either bit. Keep the bit on a 0 edge and flip it on a 1 edge. This gives exactly one lift of *any* edge word for each starting bit. On a cycle the walk must return to its starting bit, so the XOR of the edge reports must be zero. On the triangle this rules out 111. The pair reports could have come from either graph. The triple distinguishes them. The parity constraint explains exactly why. [Lean statements](../../lean/ComputationReview/EdgeReports.lean) · [Rust enumeration](../../rust/src/edge_reports.rs)

Jeremy H. Carroll's *Projection Obstruction for Factorized States* gives a physical counterpart. At graph-state time on the five-spin Ising ring, every pair has the same density matrix as the maximally mixed product. A specified three-spin measurement can distinguish the preparations. The graph calculation above supplies its own classical sample space, observation and proof. In both settings the inference to test is whether the requested answer is constant among the allowed cases giving the same record. [Carroll, §§7.6–7.8](../../../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md) · [Local five-spin calculation](projection_obstruction.md#an-exact-prediction-limit-on-the-five-spin-ring)

## Holds On (Terms)

The primitive witnessed difference motivates the bit question. These calculations also use named vertices, edge incidence, Boolean complementation, a chosen starting bit for reconstruction, and a uniform law on the 16 vertex assignments for the marginal and moment statements. Giving the observer the incidence list changes the question. Merging pair records from the same labelled trial would also reveal the full triple. Here each observed pair is a separate marginal distribution. [Binary naming](cmp-004.md) · [Continuations](cmp-008.md)

For four labelled vertices give each unordered pair an integer weight \(w_e\), with zero for an absent edge. Let \(L\) sum the weights of edges with differing bits. Enumerating the 16 assignments symbolically gives \(\mathbb E L=\tfrac12\sum_e w_e\) and \(\operatorname{Var}(L)=\tfrac14\sum_e w_e^2\). Lean proves integer identities with denominators cleared. Reading them as moments uses the uniform law and rational division. With unit weights, both graphs have mean \(3/2\) and variance \(3/4\). The question of whether all three edges can differ survives neither the two moments nor the larger collection of pair reports. [Exact identities](../../lean/ComputationReview/EdgeReports.lean)

## Discharges / Extends

**What does a colouring witness certify?** Omega's DER-192 asks for tags that differ across every edge. Its Lean development converts length-\(b\) tags to a palette of \(2^b\) colours, handles endpoints outside the declared range explicitly, and proves the one-bit decision procedure correct on well-formed inputs. The external ETH proof instead groups vertices to control the size of each class and capacity crossing between classes.

For unit edge capacities, two groups, \(g\) vertices, degree bound \(P\), and total directed off-diagonal capacity \(U\), the paper's weak bounds specialize to \(2|C_i|\le 2g\) and \(8Y_{01}\le 2U+gP\). Assign every vertex to class zero. Both bounds hold, including on the triangle, where no proper binary tag exists. Both example graphs have \(g=4,\ P=2,\ U=6\). The separate strict existence theorem in Groundwork uses \(g\ge 3K^8\) for \(K\ge2\); these four vertices illustrate the weak predicate directly. Groundwork proves the sharper variance bound \(4PU/K^2\) on its terms, while the printed estimate uses \(4PU\). [Omega source](../../../../fm/lean/math/Computation/TagColouring.lean) · [External grouping predicates](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Eight/SecNetworks_Defs.lean) · [Groundwork estimates](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Groundwork/Net/Colouring.lean)

**Which sum survives regrouping?** When two endpoint tables refer to a crossing word, both must use the same payload. Packing the payload into a longer word preserves each signed contribution if the extra bits have one legal spelling. Leaving \(p\) bits free instead multiplies a contribution by \(2^p\). The local Lean proof covers any signed integer weight and any padding length. Rust compares the direct vertex sum against independently built group tables on all 64 simple labelled graphs on four vertices. It also checks free padding and detects the effect of independently summing the two copies. The external proof uses finite reindexings, factorized interactions, shared blocks and a zero-padding guard to recover its full network value. [External value identity](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Value/End.lean) · [Local replay](../../rust/src/edge_reports.rs)

## Counterexamples / Excluded Scope

The triangle obstructs an inference from pair reports to a proper global tag. The constant grouping obstructs identifying the two certificate predicates. Neither argument prices the search. The external enumeration keeps the first successful base-\(K\) assignment during a scan costing at most \(2K^g\) abstract steps. The implementation proof separately assumes unary encodings of relevant widths and time bounds for the supplied procedures. Its final conversion assumes a clique algorithm with the specified cost guarantee. Transferring those costs to the binary tape in CMP-013, or discharging the ETH claim in CMP-029, remains open. [Search](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Eight/ViaGrouping/Search.lean) · [Implementation costs](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Eight/ViaGrouping/Keeps.lean) · [ETH obligation](cmp-029.md)

## Lean / Rust / Receipt Pointers

The 37 external module readings credit Claude (Anthropic) and Anthropic PBC's Apache-2.0 source release at revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`. The source receipt records the line range, imported modules, source identity and reading for each file. It also binds DER-192 and its two-module Lean import closure. The native replay checks twelve local declarations and five Rust tests. Lean reports no axioms for the closing-bit identity. The weighted moment and padding proofs use Classical.choice, Quot.sound and propext. The receipt records dependencies per declaration. [Evidence and individual source readings](edge_reports.json) · [Replay command and checks](../../code/claims/edge_reports.py)
