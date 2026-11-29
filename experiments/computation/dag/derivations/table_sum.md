# What does a recursive table sum cost?

AuthorityEffect None

## Statement

Give a deterministic reader a table with one independent Boolean entry for each word of length $d$. It may adapt its next point query to the answers so far and must return the exact sum of the entries. **The minimum worst-case query budget is $2^d$.** In fact, every correct reader asks every one of those addresses on every input table. Reading them in order attains the bound. The local Lean proof permits requests at other word lengths and counts repeated requests. [Local proof](../../lean/ComputationReview/TableSum.lean)

The ETH development by Claude (Anthropic) gives a different measurement of the same task on bounded natural-valued entries. Its example runs one machine at every depth. It enters and returns from both solver calls and table-routing calls. If a lookup at the outer table costs $t$, the source recurrence for this machine is

```text
W(0,t)     = t
W(d+1,t)   = 2(W(d,t+2) + 2) + 1
W(d,t) + 5 = 2^d · (t + 2d + 5).
```

At depth three and unit price, the execution reads eight words, adds seven pairs of numbers, enters 38 calls and returns from 38. That gives 91 charged operations. The exported upstream run bound permits 96. Its sharper recurrence already appears as `cost_toy` in the source. The local work proves the Boolean query minimum, rechecks the recurrence in Lean, and exercises a separate frame-by-frame execution in Rust. [Upstream recurrence and run, lines 121–139](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/Tower/Toy/Meets.lean#L121-L139) · [Local execution](../../rust/src/table_sum.rs)

## Holds On (Terms)

The lower bound supplies named binary addresses, an exact equality test, total tables with independently variable bits, and a deterministic reader with one answer per request. Fix a run and an address it skips. Completing that one entry with zero or one preserves all answers along the run. Induction on the reader gives identical subsequent requests and the same terminal answer. The two required sums differ by one. This argument works even at depth zero, where the empty word names one entry. With a promise that every entry equals zero, the known zero answer takes zero queries. [Projection obstruction](projection_obstruction.md) · [Relative binary naming](cmp-004.md)

For the recursive implementation the source additionally supplies bounded entries, a context encoding, a stack of suspended calls, a charge for handing control over, and an external query service. Its time and state-size bounds travel together. Its declared size of a word of length $d$ is $2d+1$. The readout convention makes a halted state free and the component run allows slack in its own-step count. Source credit is Claude (Anthropic), copyright Anthropic, PBC, Apache-2.0, revision `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`. [External kernel and model comparisons](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/QueryMachines/Kernel.lean) · [Frozen source and import record](table_sum.json)

## Discharges / Extends

CMP-008 tests which observations determine the requested sum. CMP-013 prices the ordered list of requests and every handover. CMP-018 uses the sum as a counting task. CMP-014 and CMP-029 expose the terms needed to convert a priced query computation to a bit machine. A lookup service must be implemented or supplied as an oracle. The source's ordinary Turing-machine transfer for closed, bit-encoded step machines has a bound of the form $q(T+1)(|x|+S+1)^q$ with a machine-dependent $q$, operation bound $T$ and state-size bound $S$. A single abstract step may operate on an entire state. The word-RAM comparison and the corresponding arbitrary-oracle transfer are described by the source as outside its Lean proof. [Cost and encoding](cmp-013.md) · [External ETH card](cmp-029.md)

The reviewed set comprises all seven `QueryMachines` modules, all twelve `Tower` modules and five directly relevant `StepMachines.Prog` files. Each reading below names a declaration that locates the claim. Twenty of these modules occur in the pinned top-level solution's import closure. The four `Tower.Toy` files are separate worked examples. [Import ledger](external_package_imports.jsonl)

| Module and declaration | What the file contributes |
| --- | --- |
| `QueryMachines.Kernel` · `QueryMachine` | Defines halt, ask, resume and own step in priority order. A run records the ordered requests, an own-step upper bound and a bound on every state. Closing a partial oracle charges one per answered query. Plugging an answering machine adds entry and return costs. |
| `QueryMachines.Runs` · `Reaches.unique` | Induction makes the result and ordered request list unique, even when two valid own-step bounds differ. Substitution concatenates the inner transcripts in order. A missing answer leaves a closed machine in its current state. |
| `QueryMachines.CombDefs` · `foldWhile` | Lifts a step machine or introduces one lookup, then defines branching, binding, looping, sums and products by forwarding requests from the active submachine. A completed submachine transfers control before another request. |
| `QueryMachines.Comb` · `close_query` | Building in an oracle commutes with the listed combinators. A single external request becomes a one-step partial lookup. Equal closed machine definitions can transfer the unit-cost run result. |
| `QueryMachines.CombRunsStatement` · `StFoldWhileRuns` | States ten trace-preserving composition rules. A bind charges one handover, a loop charges one handover per round, and a prefix bound is required on every folded accumulator. |
| `QueryMachines.CombRuns` · `foldWhile_reaches` | Proves the ten rules by lifting each local run. Sequential calls append their lists. A finite loop visits its orbit in order, adding one own step per body and concatenating the per-round queries. |
| `QueryMachines.Poly` · `close_isPolyT` | Certifies encoded initialization, step, result, request and resumption for the combinators. Closing a lookup needs a polynomial-time procedure for the oracle. Polynomial-time individual steps leave the number of steps open. |
| `Tower.Defs` · `SelfCallRuns` | Defines a single stack machine for variable-depth recursion. Global requests escape the stack and local table requests run up the saved context chain. The run theorem requires decreasing child levels, good contexts, state bounds, and priced solver and table procedures. |
| `Tower.Kernel` · `wfQuery` | Specializes the query-run rules. Halting adds no charge, an own step adds one, and a request adds its specified price only when the oracle supplies the answer. |
| `Tower.Runs` · `selfCall_from` | Induction on decreasing call depth, then the component run, realizes call and return on a stack. Each recursive call costs its child run plus two transfers and the stack size bound includes all suspended states. |
| `Tower.Chain` · `chain_facts` | Threads context validity, level and size through the list of suspended contexts. Solvers and table requests have different decreasing measures. Query price is recursively updated by the table procedure plus two transfers. |
| `Tower.TowerRuns` · `nest_within` | Simulates solver and table-procedure runs with their environments. The final source theorem gives a bounded run for each good context under the supplied Meets proof and the declared table and global prices. |
| `Tower.Poly` · `rstep_poly` | Constructs a polynomial-step certificate for self-call using the encoding of lists of states. The dispatcher inspects the top entries and composes the previously certified component operations. |
| `Tower.PolyTower` · `towerIsPoly` | Builds certificates for the five functions on tagged solver and procedure frames. The same encoded transition system serves every depth once context carrying and both component certificates are supplied. |
| `Tower.Cost` · `costSlowDown` | Solves the generic recurrence at the level of monotonicity and slowdown. For nonnegative affine own/call/query cost functions, multiplying an external price by an integer x at least one increases the bound by at most that factor. |
| `Tower.Toy.Defs` · `ToyRuns` | Defines the binary-table sum and the two machines. The solver adds its two child answers. A table procedure prepends one address bit. The mathematical sum defaults missing entries to zero, while a good instance supplies every entry at the requested depth. |
| `Tower.Toy.Spec` · `sumF_congr` | Identifies the recursive value with enumeration of words of the specified length and bounds it by the largest entry times their number. The result depends only on that layer of the table. |
| `Tower.Toy.Machines` · `toyPoly` | Supplies polynomial-step certificates for the solver and the table procedure, including the latter's identity own step, then applies the general tower certificate. |
| `Tower.Toy.Meets` · `cost_toy` | Exhibits component run and size witnesses and solves the cost recurrence exactly. The exported run theorem rounds the recurrence upward by five. The four toy modules lie outside the main solution's import closure. |
| `StepMachines.Prog.Stepped` · `ofFun_runs` | Relates bounded runs to iteration with halted states fixed. Any supplied function fits the one-step operational interface. Bind counts a handover and the fold counts each round with bounds on all intermediate accumulators. |
| `StepMachines.Prog.Comb` · `both_runs` | Branch selection happens at initialization. Sequentially computing both results retains the first result and costs one handover. The resulting map or multiplication can occur at readout. |
| `StepMachines.Prog.Range` · `firstRange_runs` | A range fold charges the body plus one at every index and bounds the accumulator size at every prefix. The least passing index is remembered while the loop still visits the whole range. |
| `StepMachines.Prog.Spec` · `ServesInst` | Specifies integer tensor-entry procedures only on well-formed label queries and bounds absolute entry values, time and state size. Network evaluation also supplies the label domains, procedure bounds and network size. |
| `StepMachines.Prog.SideBasics` · `size_bools` | Derives size 2d+1 for a d-bit Boolean list, monotonic natural sizes, and size k+2 for 2 to the power k. Relates a mapped range to the finite-domain list encoding. |

## Counterexamples / Excluded Scope

A query for an absent entry has no answer. The source's mathematical `sumF` uses a default zero, but the operational run requires a present answer at each relevant address. Locally, changing one present zero to an absent entry stops execution at that exact address. Giving each lookup a zero price still leaves all $2^d$ requests in the transcript. An operation bound by itself cannot recover their number under arbitrary prices.

Counting entries over $2^d$ independent positions gives an exponential query bound in the **address length**. Relative to the number of entries the scan is linear. A succinct formula can constrain the entries, and a reader of program source can use operations unavailable to a point-query reader. The obligations for ETH, P versus NP, and physical realization keep their original status. The route from the witnessed relation to stored addresses, iteration, lookup and priced transfer is still open.

## Lean / Rust / Receipt Pointers

The proof imports the locally inventoried binary-word enumeration and duplicate-free length comparison from `FromU0ToComputation.AlgorithmicComplexity`. Its source and compiled module are both hash-bound. The kernel reports `propext` and `Quot.sound` for the exact-budget theorem. The scan theorem uses `propext` alone. The Rust interpreter uses standard-library vectors and checks every Boolean table through depth three, all single missing entries through depth four, and ordered addresses, charges and maximum frame count through depth eight. The receipt distinguishes the pinned external source readings from the native local replays. [Lean](../../lean/ComputationReview/TableSum.lean) · [Rust](../../rust/src/table_sum.rs) · [Checker](../../code/claims/table_sum.py) · [Receipt](table_sum.json)
