# What a first successful leaf tells us

AuthorityEffect None

## Statement

A left-to-right search of a finite ordered binary tree can stop at its first positive leaf and still answer whether any leaf is positive. The answer hides how many other positive leaves exist and how much work the search used. Even the *entire ordered sequence* of leaf answers can hide traversal cost. This gives a computation example of Jeremy H. Carroll’s question about which observations distinguish two underlying states. [Projection obstruction](projection_obstruction.md)

## Holds On (Terms)

Take a finite tree with one Boolean at every leaf and exactly two ordered children at every fork. Start with the root on a stack. Charge one visit for popping a node. For a fork, push its right child and then its left. For a leaf, record its answer and terminate on true. Let $v$ be the number of visits, $t$ the number of tested leaves and $s$ the number of subtrees still on the stack at return. Height counts edges. This model supplies its own Boolean answers, left-to-right order, stack and cost unit. The external SAT machine must also obtain each answer and represent each stack entry.

## Discharges / Extends

The tested answers followed by the leaves of the deferred subtrees, in resumption order, give exactly the original leaf sequence. The verdict is its disjunction. Each visited fork increases the number of pending subtrees by one and each tested leaf decreases it by one. Starting with one subtree gives $v+1=2t+s$. At most one deferred sibling comes from each level, so $s\leq h$ for height $h$. Exhaustion costs $2t-1$ visits. With a first successful leaf at the end of a left spine of depth $d$, one leaf test costs $d+1$ visits and leaves $d$ siblings. This attains the height term for every $d$.

The external source directory contains 45 Lean modules. Each entry in the receipt identifies a declaration, its line, the scope of the file, resolved direct imports and whether the public `Solution` imports it transitively. Seventeen belong to that closure. Five end modules used to compare formulations sit outside it. The other 28 modules in the directory still matter when comparing the algorithms the authors actually specified. [Module-by-module readings](ordered_search.json) · [Pinned source from Claude (Anthropic), Apache-2.0](https://github.com/anthropics/formal-math/tree/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/threesat)

| Source | Which information reaches the next operation? | What the result costs or requires |
| --- | --- | --- |
| `Enumerate` | The named enumerator prints the ordered leaf formulas, including their side clauses. Its existential correctness field retains whether any output is satisfiable. | Printing the list and deciding by traversing it have different output costs. Summing counts needs assignment-wise coverage and disjointness on a common variable domain. [Enumeration and variable-domain review](suffix_memory.md) |
| `Suffices` and `Exits` | `satLoop` tests the emitted formula $\psi\cup\mathcal N$ and stops at the first positive result. The tested prefix suffices for disjunction. | The callback may charge an additive polynomial in $n$ and need only meet the sparse-input contract for $m\leq Mn$. The walk pays for the searched prefix and stack depth. Its orbit implementation also accounts for termination. |
| `ThreeSatOnTree` and `ThreeSatPrinted` | `satC` walks the tree and tests the bare $\psi$ at every leaf. The source supplies an existential cover for this representation. `SATCp` instantiates the callback with the named count procedure. | The callback contract covers all clause counts. For each $\delta>0$ the proof chooses a threshold and level; the resulting step bound has the form $c2^{\delta n}$. The sparse exponent is chosen using $\delta/(3M)$. |
| `Printed` and `Given` | A clique calculation composes query services, chooses between equal-value row and column networks, sums signed terms and uses a divisibility identity. The named grouping machine passes the entry bound $B'$ explicitly. | A unit-price table call is a term of the clique model. Substitution charges the service and two overhead steps per call. `Given` packages correctness together with the polynomial elementary-step requirement. The resulting decision propositions share a type. The proof that the infimum of positive rates is zero supplies a machine for each prescribed positive rate. |

The sparsification threshold and the price of a table service both appear as $\tau$ in different interfaces. They have distinct meanings. Input encoding, state sizes, polynomial-time elementary operations, and the conversion to the external Mathlib Turing machine are additional terms on any time claim. The repository’s DER-193 uses a forced extension to preserve a zero count in its own bounded-width construction. Moving that count to the external machine requires a compatible encoding and a size and time bound. [External comparison](cmp-029.md)

## Counterexamples / Excluded Scope

Write a fork as a pair. Both $((1,0),0)$ and $(1,(0,0))$ report the full sequence $[1,0,0]$ and stop with the tested prefix $[1]$. They cost three and two node visits respectively. Keeping the second shape and replacing its leaves by $[1,1,1]$ preserves the first-hit report while changing the positive count from one to three.

A toy formula $\psi=(x)$ and side clause $\neg x$ distinguish the two callback interfaces on arbitrary inputs. The bare formula is satisfiable and their conjunction is unsatisfiable. Reachability of that pair as a package-generated leaf is a separate question. Each procedure uses its own theorem about its generated leaves. The local tree lemma assumes leaf answers already exist and prices only node visits. The external algorithms’ clause processing, bit operations, table queries, printing and machine simulation need their own evidence.

## Lean / Rust / Receipt Pointers

The recursive Lean scanner proves the ordered partition, existential verdict, visit identity, height bound and sharp family. An independent iterative Rust stack compares every ordered shape and leaf labelling with up to six leaves (3,238 trees), checks the first-hit family through depth 32, and exercises both collisions above. The receipt records the core toolchain, theorem dependencies, source hashes and executed Rust tests. External proof bodies here were read at their pinned revision. The local native replay covers the finite tree claims. [Lean](../../lean/ComputationReview/OrderedSearch.lean) · [Rust](../../rust/src/ordered_search.rs) · [Receipt](ordered_search.json) · [Replay](../../code/claims/ordered_search.py)
