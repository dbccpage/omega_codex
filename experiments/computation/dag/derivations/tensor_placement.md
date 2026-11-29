# Which party holds each index?

AuthorityEffect None

## Statement

A coarse record can hide the answer to a question. Regrouping a tensor poses a different problem. The parties can retain every entry while changing who is allowed to use which indices in a product. Consider two equality tests on four bits,

$$T(a,b,c,d)=[a=c][b=d].$$

For a chosen split $L|R$, ask for the least $k$ such that $T=\sum_{i=1}^k f_i(L)g_i(R)$ over the binary field. For $ac|bd$, one party tests $a=c$ and the other tests $b=d$. One product suffices and the tensor has a nonzero entry. For $ab|cd$, the four rows are the four coordinate vectors. Each row must be a sum of the same $k$ right-hand factors, so four factors are necessary and sufficient. The split $ad|bc$ permutes these four rows and gives the same minimum. All three descriptions have the same sixteen entries. The terms governing local computation change the answer.

Jeremy H. Carroll gives a complementary test in *Projection Obstruction for Factorized States*. At the graph-state time on the specified Ising ring, local two-site records agree with a maximally mixed product, yet a three-site observable distinguishes them. In that example the record forgets something measured by the task. In the four-bit example the reshaping is invertible. Recording the split alongside the entries lets a reader tell which factor-count question was asked. [Carroll, §§7.6–7.10](../../../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md) · [Computation examples of the fiber test](projection_obstruction.md)

## Holds On (Terms)

The local minimum compares all sums of binary products whose left and right arguments obey the declared split. Each party can use any function of its own arguments. The cost is the number of products. The external paper uses finite tensors over a named field, party-local restrictions, disjoint sums, products, and a specified preorder for asymptotic conversions. The source's gauges use infima and suprema. Its proofs using choice and compactness leave the construction of a uniform evaluator and its bit cost open. [Tensors](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Tensors.lean) · [Gauges](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Gauges.lean) · [Prices](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Prices.lean)

The crossing proof counts pairs of finite subsets of natural numbers with equal cardinality. Each index $i$ contributes $2i+1$ to the energy. Thus the total is even. The first energy class with two states of size one is at energy four and consists of $({0},{1})$ and $({1},{0})$. Write $P(E)$ for the number of states of energy at most $E$. Interleaving the two coordinates with opposite residue order preserves the source's energy formula. Locally $P(2)=2$ and $P(8)=12$. The image of the two-fold interleaving occupies four of the twelve slots. [States](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/States.lean)

## Discharges / Extends

At energy four on both wires and size one on each, the source's signed determinant gives integer coefficient tables $\Psi_N$ for $0\leq N\leq16$. The words at $c,d$ have their two components reversed when forming the determinant. Summing the seventeen coefficients gives $T$. The local proof constructs the polynomial by integer arithmetic. Rust constructs the underlying matrix at integer points and recovers the coefficients by interpolation. [External coefficient identity](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Identity.lean)

For $N=8$ on $ab|cd$, using lexicographic bit pairs on both axes, the matrix is

$$
\begin{pmatrix}
10&-8&-8&4\\
-8&10&14&-8\\
-8&14&10&-8\\
4&-8&-8&10
\end{pmatrix}.
$$

Its determinant is $-1920=-2^7\cdot3\cdot5$. Its bottom-right three-by-three minor is $-448$. Every entry is even. Using the canonical map from the integers to the field and the standard characterization of rank by nonzero minors gives the following classification.

| Field characteristic | Rank of this coefficient | Witness |
| --- | ---: | --- |
| 2 | 0 | Every entry maps to zero. |
| 3 or 5 | 3 | The determinant vanishes and the indicated minor survives. |
| 0 or a prime greater than 5 | 4 | The determinant survives. |

The general linear-algebra criterion and its field interpretation are imports. The Lean declarations compute the integer matrix, its two minors, entry parity and the coefficient sum. Rust also checks all minors over the rationals via integer determinants and in characteristics 2, 3, 5 and 7. In characteristic two the middle coefficient disappears while the sum of the coefficients still recovers both equality tests.

The external identity bounds the number of product terms for coefficient $N$ by $(N+1)P(N)$ on $ad|bc$ and $(\Theta-N+1)P(\Theta-N)$ on $ab|cd$. The paper then transfers the integer expansion to the chosen field and combines the bounds with asymptotic state counts and price inequalities. Follow the individual source readings in the receipt to see where each term enters. Claude (Anthropic) authored the upstream work. Its packages carry Anthropic, PBC's Apache-2.0 notices. The finite calculations here are local comparisons. [Crossing argument](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Crossing.lean) · [Forty source readings, revision and imports](tensor_placement.json)

## Counterexamples / Excluded Scope

For a single equality test, moving both input ports to the same side changes the minimum from two products to one. At width zero there is also genuine information loss if a reader maps an absent word and a present empty word to the same empty list. These examples distinguish a change of permitted operations from a change of observable information.

A constructive encoding and simulation cost would still be needed to interpret a party-local linear map as computation on a Turing machine. The factor count and the finite determinant leave the external hierarchy claim, P versus NP, and the physical interpretation of a tensor open in this DAG. [External VP/VNP card](cmp-028.md) · [Cost and encoding](cmp-013.md)

## Lean / Rust / Receipt Pointers

The Lean file imports Std and uses Lean's implicit Init. The Rust tests use the standard library. The receipt records the axioms reported by Lean for every named declaration, source hashes, external imports and individual DAG routes. Run the following from the repository root to replay the sixteen Lean declarations and four Rust tests.

```powershell
python -B experiments/computation/code/review_corpus.py replay
```

[Local Lean](../../lean/ComputationReview/TensorPlacement.lean) · [Local Rust](../../rust/src/tensor_placement.rs) · [Replay and receipt validation](../../code/claims/tensor_placement.py) · [Receipt](tensor_placement.json)
