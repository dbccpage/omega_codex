# Which leaves may be counted together?

AuthorityEffect None

## Statement

For a decision procedure, one accepting leaf is enough. A counter that adds accepting leaves must account for how many times each original assignment occurs. For two leaves with sets of assignments \(L,R\) on the same finite domain,

\[
|L|+|R|=|L\cup R|+|L\cap R|.
\]

If their union gives the parent exactly, the extra count is the intersection size. Without coverage, one lost assignment and one double-counted assignment can cancel in the total. Testing equality on every singleton assignment detects both errors. The local proof gives the equivalence for arbitrary finite lists, allowing repeated inputs with their multiplicities. [Lean proof](../lean/ComputationReview/LeafMultiplicity.lean) · [Rust enumeration](../rust/src/leaf_multiplicity.rs)

## Holds On (Terms)

Declare the variable domain, its Boolean assignments, the parent predicate and both leaf predicates. Keep the assignments on the same domain when counting. The external reduction additionally supplies CNF syntax, a unary variable count, fixed width, width reduction, the tree rule and its thresholds, a machine for each requested exponent, and a particular input encoding. Its machine-time argument needs bounds on state size, the encoded input length, and the implementation cost of each step. The [source register](leaf_multiplicity.json) gives a line anchor, credit, direct imports and file hash for each of the 23 readings.

## Discharges / Extends

Consider the clause \(x\lor y\). A leaf for \(x\) accepts two of the four assignments, and a leaf for \(y\) accepts two. Their OR gives the right answer on all four. Their counts add to four, although the parent has three models. Appending \(\neg x\) to the second leaf gives two plus one. Declaring an unused third variable doubles the parent count to six and the unguarded sum to eight. This example illustrates a branch with a supplied heart; it makes no claim about when a particular sparsification threshold selects this formula.

In the external counting proof the heavy branch stores the negation of **each** heart literal. Branch selection never reads that side list, so appending clauses there commutes with tree traversal. Their semantics still matter when counting at a leaf. Appending tautologies preserves all counts. Dropping the heavy branch’s witness restrictions can change them. `SplitCount.Disjoint.stDisjointLeaves` proves pairwise exclusion directly. The counting wrapper obtains the sum from `SplitCount.Tree.stStepTwo` through `CountKSat.stStepCount`, `stRootCount` and `stSumLeaves`. Its import closure omits the separate disjointness module. [External disjointness proof](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/consequences/SplitCount/Disjoint.lean) · [Tree transfer](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/consequences/SplitCount/Tree.lean)

| Obligation | Deciding k-SAT | Counting k-SAT |
| --- | --- | --- |
| Combining leaves | Every parent assignment satisfies some leaf exactly when it satisfies the parent. The final answer is an OR. | The guarded branches partition the original satisfying assignments. Add their counts on the full declared domain. |
| Charging the leaf | If there are at most \(Bn\) clauses, the 3-CNF uses at most \((1+(k-3)B)n\) variables for \(k\ge3\). | The leaf solver charges by **clause count**. For \(w=\max(k,3)\), width reduction contributes a factor \(1+3(w-3)\) in the clause bound. |
| Output and host | One Boolean, embedded as a one-symbol word. | The network counts occurring variables. Multiply by \(2^{n'}\) for \(n'\) absent variables and write the answer in \(n+1\) bits. |
| Time | For a fixed width and positive target exponent, the simulator uses the decision procedure at half that exponent. | The same exponent allowance absorbs a polynomial in the encoded input and state sizes. Constants and machines may depend on the target exponent. |

The counting formalization credits Dell, Husfeldt, Marx, Taslaman and Wahlén for sparsification with disjoint solutions. Its rule keeps the guard on a separate list and uses its own thresholds. The decision formalization credits Impagliazzo, Paturi and Zane and uses the `thetaU` tree. Its generic transfer quantifies over a particular class of stepped procedures. The external files also state results for their named machines and encodings. [Decision terms](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/consequences/SplitSat/Defs.lean) · [Counting terms](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/consequences/SplitCount/Defs.lean)

## Counterexamples / Excluded Scope

* **Coinciding totals.** On the two assignments false and true, let the parent accept both and let each child accept only true. The three totals are 2, 1 and 1. False was lost and true was counted twice. A correct aggregate on one domain can conceal a failure on individual assignments.
* **Width zero.** Empty CNF and CNF containing one empty clause have different truth values even with zero variables. At width zero they have identical encoded words because each clause occupies zero slots. Positive width recovers the distinction. Duplicate-free clauses are needed for the stated bound in the number of variables, whereas the source decoder round-trips valid positive-width bounded clauses even with duplicates.
* **Complexity transfer.** The import ledger describes source reachability. The checks here establish finite counting arithmetic and the conditions on a proposed reduction. Full simulation costs in the U0-derived model, the remaining network and rate proofs, and the external conjecture claims remain open in this DAG.

## Lean / Rust / Receipt Pointers

The 23 new readings finish all 151 inventoried Lean files in the external ETH `proof/consequences` directory. The frozen import graph reaches 28 from `Solution`, 41 from `SplitSat.Main`, 47 from `FromPrinted.Count`, and 101 from `FromPrinted.Circuits` within that directory. The register identifies the actual modules in each closure. `SplitCount.Main.endFrom` takes a tied-machine hypothesis; the printed counting wrapper defines its own machine and applies its own `endFrom` to its own `stTiedTM`. Anthropic, PBC released the external sources under Apache-2.0. [Printed counting wrapper](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/consequences/FromPrinted/Count.lean) · [Checked register](leaf_multiplicity.json)

The five local Lean declarations include the overlap identity, exact addition given coverage, guarded partition, the singleton criterion, and a counterexample to aggregate-only testing. Rust exhausts all 65,536 pairs of leaf sets on eight assignments and checks the side guard, free-variable factor, compensating mistakes and width-zero code. [Lean](../lean/ComputationReview/LeafMultiplicity.lean) · [Rust](../rust/src/leaf_multiplicity.rs) · [Replay](../code/claims/leaf_multiplicity.py)

## How many violated clauses may be marked?

For one assignment let \(v\) be the number of violated clauses in a layer. The signed contribution of its marked subsets with at most \(w\) clauses is
\[
S(v,w)=\sum_{j=0}^{\min(v,w)}(-1)^j{v\choose j}.
\]
The empty subset contributes one. Splitting on whether a particular clause is marked gives \(S(v+1,w+1)=S(v,w+1)-S(v,w)\). Lean proves from this recurrence that \(S(v,w)=[v=0]\) for **every** \(v\le V\) exactly when \(w\ge V\). The first possible failure, \(v=w+1\), always has nonzero signed weight. Rust enumerates the actual subsets for all \(V\le10\) and \(w\le11\). [Local Lean proof](../lean/ComputationReview/LeafMultiplicity.lean) · [Rust enumeration](../rust/src/leaf_multiplicity.rs)

For the formula with unit clauses \(x\) and \(y\), take an empty unsigned first layer and put both clauses into one signed layer at cutoff one. In assignment order \(00,01,10,11\) its contributions are \(-1,0,0,1\). The observed sum is zero, and the true model count is one. Now impose the later layer \((x)\). Every assignment satisfying that later layer violates at most one of the two earlier clauses. The later layer gives assignment \(00\) weight zero, and the sum correctly returns one. This is the precise suffix condition in Claude (Anthropic)'s `Good` predicate. The construction proves that its layer-placement calculation obtains that condition. [Original definitions](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/rates/PaddedDescent/F/MarkMath.lean) · [Product over good layers](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/rates/PaddedDescent/F/MarkSums.lean) · [Layer placement](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/rates/PaddedDescent/F/MarkLayers.lean#L547)

The padded program also has a different cutoff. Its enumerator runs to the smaller of the requested length and the pad length. An oversized state is replaced with the declared default. Polynomial time on padded input holds even with a short pad. The value theorem separately prices the pad needed to enumerate profiles, keep the work list, build the explicit tables and finish the depth-first walk. A sparse leaf is counted, then a positive count supplies a decision bit to that walk. The final theorem gives one finite-stack machine and one constant for the width-three decision bound, with exhaustive search for inputs below the chosen threshold. [Fuel and state cap](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/rates/PaddedDescent/F/Fuel.lean) · [Padding simulation](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/rates/PaddedDescent/Pad.lean) · [Final decision theorem](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/rates/PaddedDescent/Main.lean#L121)

The 61 PaddedDescent files span 10,346 lines and 273 direct imports, including 84 outside the ETH package. All 61 occur in its pinned Solution import closure. The two local signed-subset theorems use `propext` and `Quot.sound`. The correspondence rests on the include/omit recurrence on finite subsets; the local witness takes the violation count as input. Reconstructing the capped program on an Omega machine also requires producing layers, validating the parameter bounds, and charging for the pad and each encoded state. [Per-file readings](../source_inventory.jsonl) · [Direct imports](external_package_imports.jsonl) · [Local replay](native_replay.json)
