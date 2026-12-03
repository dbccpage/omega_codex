# Counting models and reversing a model

AuthorityEffect None

## Statement

A connected graph built from the ten-report equality block has exactly two satisfying assignments. Reversing one assignment into the other can still be costly. For the 15-block Petersen assembly, every walk that changes at most one port per step reaches a state with at least **six** violated reports. For a chain with the same 150 reports, the source constructs a walk with at most two. Counting the two models and finding a low-defect path between them ask different questions of the same constraints. [Equality models](../../../../fm/lean/math/Computation/ShortcutsAndQuantitativeErasure.lean) · [Graph and chain path definitions](../../../../fm/lean/math/Computation/ReplacementCostAndReversalBarrier.lean)

## Holds On (Terms)

An edge has two shared endpoint bits and seven private bits. Each of its ten reports requires at least two different values among three ports. A model satisfies every report. The reversal starts with every vertex bit false and ends with every vertex bit true. Each allowed move changes at most one global port. The path cost is the maximum number of simultaneously violated reports, including the endpoint states. The static count uses one bit per connected component, including isolated vertices. Every equality edge then has a unique compatible filling of its seven private bits. This gives exactly \(2^{c(G)}\) models of the assembly.

## Discharges / Extends

**How the bound of six follows.** Project each state to the set \(S\) of true vertices. Every crossing edge violates at least one report in its own block. A single-port step changes \(|S|\) by at most one, so a reversal of the ten vertices must pass through \(|S|=4\). Every four-vertex subset of the Petersen graph has at least six crossing edges. One can see the reason without enumeration. The graph is cubic and has no cycles of length three or four, so four vertices span at most three internal edges. The cut therefore has at least \(3\cdot4-2\cdot3=6\) edges. The local Lean proof checks all ten-bit colorings against the source’s exact edge list. Substituting target four and bound six into its general reversal theorem gives the assembly result. The original card uses target five and yields five. [Source theorem and archived dependency census](reversal_costs.json) · [Local four-vertex bound](../../lean/ComputationReview/ReversalCosts.lean)

**What the lower bound measures.** For the vertex-only walk, the exact minimum peak cut is six. Flipping \(0,1,2,3,4,5,7,6,8,9\) gives cut sizes \(0,3,4,5,6,5,6,5,6,3,0\). Rust independently searches the graph of all 1,024 vertex assignments at thresholds five and six. For fixed endpoint bits, all 128 private fillings of a block give the following minima. Independence of the private bits lets every block attain its minimum simultaneously at a *fixed* vertex assignment. An upper bound on the cost of a full walk also needs a sequence of private flips connecting those fillings. [Lean walk certificate](../../lean/ComputationReview/ReversalCosts.lean) · [Rust enumeration](../../rust/src/reversal_costs.rs)

| Endpoint bits | Minimum violated reports | Private fillings attaining it |
| --- | ---: | ---: |
| 00 | 0 | 1 |
| 01 | 1 | 15 |
| 10 | 1 | 15 |
| 11 | 0 | 1 |

For a fixed true-vertex set of cut size \(b\), the minimum total defect is \(b\) and exactly \(15^b\) private fillings attain it. Costs add across the disjoint lists of reports, and the numbers of independent choices multiply. Thus even a minimum defect value can conceal many possible underlying configurations.

For a single free block the exact reversal cost is one. Starting at bit mask 79, flipping ports \(1,4,2,5,0,7,3,6,8\) ends at 432 with peak one. These two masks are the only zero-defect states and differ in nine bits. The source’s peak-two route flips port zero first and port one last so that copies can be joined in a chain. The one-block optimum uses a different order. [Finite walk and lower-bound check](../../rust/src/reversal_costs.rs)

## Counterexamples / Excluded Scope

- A single not-all-equal report on \(a,b,x\) has support at all four boundary pairs \(a,b\). Its four extension counts are \(1,2,2,1\). Both table derivations have peak arity three and write twelve entries. Projecting out \(x\) twice doubles the weights. For arbitrary count derivations the source proves positivity on satisfying assignments. Exact extension counting needs restrictions on which factors and hidden variables may be reused.
- For equalities on the infinite expander family, the count is two even though every complete read-once contraction in the stated system writes at least \(2^{\lfloor N/43\rfloor}\) entries. On \(k\) parallel equality wires, the compact evaluator compares at most \(k\) coordinate pairs. A full table over their \(2k\) boundary bits has \(2^{2k}\) entries. These give a counterexample to transferring a cost for that table representation to every algorithm. [Expander shortcut and coordinate evaluator](../../../../fm/lean/math/Computation/ShortcutsAndQuantitativeErasure.lean)
- With \(n\) vertices, \(m\) reports, and \(r\) erased witness marks, the array-backed decision procedure enumerates both choices of each missing mark and checks bipartiteness at each leaf. Its proved counter is at most \(2^r(13n+21m+7)\) under unit-cost indexed-array access. The functional version instead bounds graph visits. On eight edgeless vertices the functional counter returns 17 while the nested color lookup makes 28 key comparisons. With the single edge \((6,7)\), the theorem checks 22 visits. The source comment also gives 34 key comparisons for this input. The local Rust implementation counts those 34 directly. Transporting the array bound to the local tape requires an encoding and a charge for addressing. [Source code and store terms](../../../../fm/lean/math/Computation/ShortcutsAndQuantitativeErasure.lean) · [Independent lookup counter](../../rust/src/reversal_costs.rs)
- One source comment says that looking up a missing component root returns index zero. The definition returns the **length** of the searched list. For example, looking up 2 in \([0,1]\) returns 2. The model-count proof looks up a representative proved to belong to the roots and is unaffected. The local proof checks the general absent-key statement against the exact source definition. [Lookup proof](../../lean/ComputationReview/ReversalCosts.lean) · [Source membership theorem](../../../../fm/lean/math/Computation/ShortcutsAndQuantitativeErasure.lean)

## Lean / Rust / Receipt Pointers

Both project modules received full source readings. The span register covers the support and count systems, the local and chain walks, the universal graph barrier and the Petersen witness in DER-44984. For DER-44990 it covers the component quotient, graph models, signed triangle, compact equality evaluator, erased-mark completion, reference visits, and indexed store refinement. The archived Linux receipts at the guide revision list 51 and 49 named Lean declarations respectively, including private results. Their recorded dependencies use only Lean core’s `propext` and `Quot.sound`. The local four-vertex bound and route were checked on the pinned Windows toolchain. The sharp cost for the full 115-port Petersen assembly remains open here. [Source spans, import hashes and receipts](reversal_costs.json) · [Irreducibility card](cmp-019.md)
