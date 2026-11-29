# Which queries determine whether a Boolean witness exists?

AuthorityEffect None

## Statement

Let a reader choose a point of a field, receive one polynomial value, and use that value to choose its next question. In dimension $n$ each point has $n$ coordinates. The polynomial has degree at most two in each variable and takes only zero or one on the Boolean cube. The reader must decide exactly whether any Boolean vertex has value one. **The optimal worst-case cost is $2^n$ evaluations.** This is Aaronson and Wigderson’s deterministic algebraic-query theorem. We connected the package’s fixed-list witness to the path of a reader that branches on its answers. [Aaronson and Wigderson, Lemma 4.3 and Theorem 4.4](https://www.scottaaronson.com/papers/alg.pdf) · [Local Lean](../../lean/ComputationReview/AlgebraicQueries.lean)

## Holds On (Terms)

The input arrives only through exact evaluations. The reader is a well-founded deterministic decision tree, each query costs one, and its internal work is uncharged. The package supplies decidable field equality, inverse for nonzero elements, field laws, finite bit indexing, polynomial expressions and evaluation. The formalization uses a syntactic per-variable degree bound and proves the same bound for every expanded monomial. A field can be infinite. The list of queries on any completed path is finite. The local OWE-51 packet names the ordinary tape cost and class correspondence, records no discharge and warns that its packet was truncated. There is no established translation taking a formula printed on a tape into this restricted oracle access while preserving lower bounds. [Package source](../../from_u0_to_computation/lean4/FromU0ToComputation/AlgebrizationQueryEvasion.lean) · [Model costs](cmp-013.md) · [P versus NP](cmp-017.md)

## Discharges / Extends

For a fixed list of $t$ questions, the package makes a linear equation for each point, with one unknown per Boolean vertex. Constructive row elimination supplies at least $2^n-t$ free coordinates. For each corresponding vertex $w$, interpolate one kernel vector and multiply by the multilinear indicator of $w$. The product vanishes on every query and equals one just at $w$ on the cube. This construction credits the mathematical lemma to Scott Aaronson and Avi Wigderson. The package separately credits Brilliant’s Apache-2.0 formalization at revision `2b6fa22c84152fa166864e3063b738dc25911ed9` as its blueprint. [Brilliant source revision](https://github.com/brilliant-hq/pequalnp-proofs/tree/2b6fa22c84152fa166864e3063b738dc25911ed9)

Now run the reader on the zero polynomial. If this path has fewer than $2^n$ questions, the package supplies another permitted polynomial with exactly the same answers along it and a Boolean witness. Induction down this particular path gives the same next question at every stage and the same final verdict. Exact correctness requires opposite verdicts. The matching reader scans the Boolean vertices, accepts the first one, and otherwise rejects after $2^n$ queries. The proof includes $n=0$, when the cube has one vertex.

### Does the reader have to ask at the vertices themselves?

| Field | What the proof establishes |
| --- | --- |
| Three elements, any dimension | Every Boolean vertex must occur on the zero path. For each $w$, the product of $1-(x_i-w_i)^2$ over coordinates equals one at $w$ and zero at **every other field point**. Each nonzero residue squares to one. Missing $w$ therefore leaves its indicator indistinguishable from zero regardless of the other questions asked. |
| Five elements, one dimension | Two questions at $2$ and $3$ suffice without visiting either Boolean input. Every quadratic satisfies $p(1)+3p(0)=p(2)+3p(3)$ in this field. For Boolean endpoints $(p(0),p(1))=(0,0),(0,1),(1,0),(1,1)$, the left side is respectively $0,1,3,4$. Testing for a nonzero result decides OR. The proof checks the identity for each monomial of degree at most two and transports it through the package’s polynomial expansion. |

In the archived two-bit, three-element example, querying $(2,2)$ produces a list of three free coordinates. In fact **all four** singleton Boolean truth tables remain possible. The list certifies a sufficient collection. Interpreting its length as the number of all compatible singletons would lose the fourth. Rust independently evaluated all 19,683 bivariate coefficient arrays. Exactly 3,888 satisfy the Boolean promise. For each of the 512 possible subsets of the nine field points, the test checks exactly which Boolean tables remain possible on the zero transcript and counts the compatible polynomials across those tables. Over the five-element field it checks all 125 univariate coefficient triples, including the 20 that satisfy the promise. [Finite checks](../../rust/src/algebraic_queries.rs) · [Receipt](query_and_sat_evidence.json)

## Counterexamples / Excluded Scope

Querying an explicit formula, branching nondeterministically and sampling with error are different input or correctness terms. A SAT solver can read a clause and rule out many assignments at once. The query lower bound cannot be charged to that solver without accounting for the access it has to the formula. The width-independent SAT encoding in the ETH archive makes this distinction concrete. [SAT input and costs](eth_free_code.md)

The Stage 29 comparison-propagation note asks another question about what survives an observation. With a symmetric rational positive-semidefinite Gram matrix $K$ on a finite closed label set and a supplied successor matrix $J$, agreement of all future comparisons follows from $J(\ker K)\subseteq\ker K$. A full kernel basis suffices to check that condition. Greater structure is needed for an isometry. In fixture E descent holds, yet two orthogonal visible labels map to the same visible label, so the quotient action loses injectivity. The four-point recurrence example lacks its last successor and falls outside the closed-carrier test. These are the source’s written arguments and reported runs at their stated revisions. The field-query theorem uses polynomial evaluation and a Boolean promise. [Stage 29 source](../../../../dag/derivations/29_computation/comparison_propagation.md)

## Lean / Rust / Receipt Pointers

The local proof imports the package’s actual module. Its generated C package entry calls `Init` twice and eight subject initializers, with a return-on-error check after each call. This loader supplies no additional query theorem. The receipt binds the package source, compiled object, generated entry and OWE-51 packet by content hash. It records the native Lean dependency report for each new public theorem and the exact Rust checks. [Proof](../../lean/ComputationReview/AlgebraicQueries.lean) · [Verifier](../../code/claims/query_and_sat.py)
