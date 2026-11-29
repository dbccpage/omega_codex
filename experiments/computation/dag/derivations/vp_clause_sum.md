# When a weighted clause sum counts satisfying assignments

AuthorityEffect None

## Statement

Anthropic’s VP–VNP archive calls a product of literal tests a *clause* in its weighted grid sum. In the ETH archive a CNF clause is a disjunction. For a CNF with clauses $C$, complement every literal sign before using the grid convention, and give each clause weight zero. On each assignment the product is then exactly the indicator that the CNF is satisfied. Summing over the Boolean cube gives the natural model count before reducing it in the coefficient field. [Claude (Anthropic), grid definition and proof](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Grids.lean) · [SAT input convention](eth_free_code.md)

## Holds On (Terms)

The same variable indices, signs and assignment set must be used on both sides. In `Paper.clauseSum` the factor is the clause weight when **all** listed literal matches succeed and one otherwise. A disjunction fails exactly when all its complemented literals match. Empty disjunctions and empty products satisfy the local identity with their usual zero and one conventions. Applying the archive’s grid-to-circuit corollary additionally requires that every clause be nonempty, every variable occur, and the weights be constants or single variables. The compiler charges the number of literal occurrences. [Credited source and import records](vp_clause_sum_evidence.json)

## Discharges / Extends

| Source modules read in full | What happens to the computation |
| --- | --- |
| `Paper.Grids`, `Paper.HcGrid`, `Nc.Rate.Defs` | The permanent construction accepts a commutative ring with $2h=1$ and a matrix size of at least three times the number of incidences. The Hamiltonian-cycle construction works in every commutative ring at a size of at least forty times that number. The two maps from incidences onto row and column labels must be surjective. These are sufficient size bounds. |
| `Nc.PermCoeff`, `Paper.Ryser` | In the product of the row linear forms, extracting the squarefree monomial that uses every column once sums exactly the permutations. Reducing modulo the squares preserves this coefficient. Ryser’s separate witness sums over column subsets. Choices that leave a column unused cancel. Its witness circuit has size and degree bounds of $40(n+1)^4$ and gives membership of the permanent in VNP over every field. |
| `Nc.PermValiant`, `Nc.Rate.Circuit` | Substituting an affine expression in at most one variable into each input costs at most five gates per original gate. The approximation version preserves every required nonpositive Laurent coefficient under that substitution. |
| `Paper.LowDeg`, `Paper.LowDegChains` | Specializing to a formal line recovers each homogeneous component as a univariate coefficient. The program computes the degree-truncated value with an explicit bound on steps, program size, constant-table size and lookup height. Constants associated with the circuit can depend on it. This is a different access model from evaluating a black-box polynomial. |
| `Nc.Rate.Transfer`, `Paper.Transfer`, `Paper.Fields` | To transfer an integer polynomial’s circuit, both fields map to a common nonzero ring of the same characteristic. The finite set of circuit constants lies in a subring that specializes to the algebraically closed field. The proof uses the maximal-ideal and point form of the Nullstellensatz. For approximation the archived proof first truncates to Laurent polynomials and specializes their finite coefficient sets. The final lower-bound statement gives one positive constant and a threshold per characteristic. HC includes characteristic two. The permanent lower-bound branch needs characteristic different from two. |

Ryser’s witness, the half used by a particular gadget, and the claimed asymptotic circuit lower bound are three distinct results. For instance, the coefficient identity for the permanent holds in characteristic two, where the equation $2h=1$ has no solution. Our Rust check evaluates the coefficient by dropping terms containing a repeated column, and compares it independently with the six permutation products and the eight signed subset terms for all 19,683 three-by-three matrices with entries in $\{-1,0,1\}$. [Independent replay](../../rust/src/vp_clause_sum.rs)

## Counterexamples / Excluded Scope

On one variable, $x\lor\neg x$ has two witnesses. The conjunction of the two unit clauses $x$ and $\neg x$ has zero. Both give residue zero in characteristic two, even though every variable occurs, all clauses are nonempty and the SAT answers differ. This blocks decoding SAT by testing whether the field value is nonzero. Knowing that the natural count is smaller than the characteristic suffices for that test. No such promise follows from the polynomial projection. The ordinary tape-time P versus NP question remains open in this DAG. [Counting and cancellation](cmp-018.md) · [External VP–VNP](cmp-028.md)

## Lean / Rust / Receipt Pointers

The six local Lean theorems cover the per-assignment identity, its sum on any enumeration (including multiplicities), the bounded-count criterion and the two one-variable formulas. Rust independently expands the auxiliary grid bits on 400 two-variable ordered formula pairs. All twelve external files are in the archived `Solution` import closure at revision `11b6c7e3`. Their presence there and the local finite checks do not establish a fresh native replay of the external asymptotic theorem. [Local Lean](../../lean/ComputationReview/ClauseSum.lean) · [Sources and checks](vp_clause_sum_evidence.json)
