# Certify any positive global gap for any four bases in $\mathbb C^6$

**Statement.** Give one explicit rational $\delta>0$ and a checkable way to return a witness for **every** ordered quadruple of orthonormal bases $B_0,B_1,B_2,B_3$ in $\mathbb C^6$. For each input, return $0\le r<s<4$ and original column indices $0\le i,j<6$ such that

$$
\left|\,|\langle b_{r,i},b_{s,j}\rangle|^2-\tfrac16\,\right|>\delta.
$$

**Result on the published terms.** The order-three symmetry coverage for exact triples and Sun’s clock-invariant single-ray theorem imply that the 156-coordinate residual in the proof has no zero. Its integer coefficient bound supplies $\eta=10^{-6400\cdot 9^{156}}$ for arbitrary ordered quadruples. Scanning the 108 entries of the first three bases and the 18 entries against column zero of the fourth already suffices. An independent proof of positivity, or a direct exclusion of a fourth basis at an explicit tolerance, is still needed to remove reliance on the imported symmetry coverage. [Proof and indexed selector](../quantitative-gap/proof.md) · [Proof dependencies](../derivations_dag.md#q6-witness)

**Holds on (terms).** Each input basis is orthonormal. The same $\delta$ works for all inputs. Common unitary changes of coordinates preserve every squared overlap. If a proof permutes the bases or their columns, its witness must map back to the input order. [Machine-readable target](../derivations_dag.json)

**Discharges / extends.** For a quadruple $B$, let $D(B)$ be the largest of its $6\cdot36=216$ absolute discrepancies in the display. Set $\Delta_6=\min_{B\in U(6)^4}D(B)$. The minimum exists because $U(6)^4$ is compact and $D$ is continuous. A minimizer has value zero exactly when it is a MUB quartet. Thus qualitative nonexistence implies $\Delta_6>0$. Any independent proof must establish a particular rational $0<\delta<\Delta_6$ and recover a violating entry. Given rigorous approximations to the input, one can refine enclosures for all 216 entries until one lower bound exceeds $\delta$. The strict inequality guarantees termination.

**Counterexamples / excluded scope.** **$1/40{,}000$ is a candidate to test globally.** The deposited bound applies when the references are the standard and Fourier-family bases and the other two bases are exactly unbiased to both. Five of the six pair discrepancies then vanish, so the witness must lie between the two completing bases. An exactly verified arbitrary quadruple with $D(B)\le 1/40{,}000$ would refute that candidate and leave smaller margins open. [Fourier theorem](../manuscript/forced-rays/local-replacement/fourier-witness.md) · [Rust replay](../manuscript/forced-rays/local-replacement/fourier-witness-replay.md)

**Lean / Rust / receipt pointers.** The bound above is proved on imported terms. The two independent routes below remain open. Either would suffice with full input coverage and a strict gap at original indices. [Dependency graph](../derivations_dag.md#goal-global-gap)

## The fourth-basis obligation

Fix one explicit rational $\delta>0$. Take **every** ordered triple $T=(B_0,B_1,B_2)$ for which all 108 internal discrepancies are at most $\delta$. Form the set of unit vectors whose 18 readings against that triple are in the closed band,

$$
S_\delta(T)=\{x\in\mathbb C^6:\ \|x\|=1,\quad
\bigl|\,|\langle b_{r,i},x\rangle|^2-1/6\,\bigr|\le\delta
\quad(0\le r<3,\ 0\le i<6)\}.
$$

**Equivalent obligation at a chosen tolerance.** For every such $T$, $S_\delta(T)$ contains no six pairwise orthogonal unit vectors. This is equivalent to the global target at that same $\delta$. If the triple already violates the band, an internal entry is the witness. Otherwise six orthonormal columns of a fourth basis cannot all belong to $S_\delta(T)$, so some original column $j$ has a reading against an original $(r,i)$ with discrepancy strictly greater than $\delta$. Conversely, six orthogonal members of $S_\delta(T)$ would complete a quadruple with all 216 entries in the closed band. The scan above recovers the offending indices. Either proof route below can establish this statement.

At $\delta=1/40$, a uniform pure-state collision floor above $1/6+6\delta^2=409/2400$ would have excluded even one compatible vector. The exact triple $(R,H,K)$ disproves that sufficient bound. Its largest internal discrepancy is $14/591<1/40$, and an explicit state has collision cost below $409/2400$. One of that state's readings already misses $1/6$ by $31/1230>1/40$. The example leaves the fourth-basis obligation open at $1/40$ and the separate candidate $1/40{,}000$. [Matrices, state and exact Rust replay](approximate_triple_floor_counterexample.md)

For the 126-entry proof specifically, a sufficient replacement for the imported coverage is the following exact statement. Every exact complex MUB triple in dimension six has a common unitary $T$ of order three, with each cube root of unity of multiplicity two. It fixes the six rays of one basis individually and permutes the original rays of each other basis in two three-cycles. An independent proof of this statement would allow the same application of Sun’s theorem and the same explicit gap. A proof that excludes a whole fourth basis can instead use orthogonality among its six columns. [Clock obligation](../derivations_dag.md#q6-symmetry) · [Single-ray reduction](../quantitative-gap/proof.md)

## Route 1. Quantify landing among the six transitions

An exact quartet has six transitions $U_{rs}=B_r^*B_s$. One pair in a region with a local quartet exclusion suffices for the qualitative contradiction. The existing Lean lemma takes this landing as a term. The identities $U_{rs}U_{st}=U_{rt}$ also hold for arbitrary unitaries, so forcing a landing requires further bounds from near-unbiasedness. [Landing theorem](../manuscript/forced-rays/local-replacement/region-pairs/QuartetLanding.lean#L5-L19)

Choose a proposed rational $\delta>0$ and assume all 216 discrepancies are at most $\delta$. Prove that one of the six pairs lands in a certified region under a common transformation applied to all four bases. Track the errors in the other two bases' completion conditions. On every region the proof can reach, certify that the local exclusion tolerates those errors and forces a discrepancy strictly above $\delta$. These incompatible inequalities give the global margin. Exact quartet landing alone gives qualitative nonexistence and the compactness argument above. It leaves the numerical tolerance to establish.

The 51-label reflected tile supplies a concrete local test. For the exact completion problem, supply the root arcs, full phase cover and clique masks, then interpret an omitted edge at the original column indices. Require the authentic fixture to pass and a correctly rehashed false one-label cover to fail at geometry. Any use for near-unbiased inputs needs a bound for their additional error. [Slice theorem](../../../fm/lean/MUB/ReflectedSlices.lean#L254-L271) · [Indexed gap lemma](../manuscript/forced-rays/local-replacement/ForcedRay.lean#L68-L85)

The WDP cochain search records missing triple-class coverage, transport, and basis gluing. Its exact functional replay uses a synthetic three-by-three example. A bound on physical overlaps would require a certificate relating the cochain residual to the four input bases. The implementation belongs to the separately licensed `engine_wdp` crate. [Cochain search](../../../code/rust/wdp/ddc/mub_cochain.rs#L1342-L1373) · [Crate terms](../../../code/rust/wdp/Cargo.toml)

## Route 2. Certify direct polynomial infeasibility

Apply the common unitary $B_0^*$, so $U_0=I$ and $U_1,U_2,U_3$ are unitary. Write each unknown entry in real and imaginary parts. For a proposed rational $\delta>0$, impose $U_k^*U_k=I$ for $k=1,2,3$ and the closed inequalities

$$
\tfrac16-\delta\ \le\ |(U_r^*U_s)_{ij}|^2\ \le\ \tfrac16+\delta
\qquad(0\le r<s<4,\quad 0\le i,j<6).
$$

These are polynomial constraints with rational coefficients. A checkable certificate that this system has no real solution establishes $D(B)>\delta$ everywhere, including the threshold boundary. Testing $1/40{,}000$ first gives a concrete question. A certified feasible tuple rules out that value and can guide the choice of a smaller rational. A numerical search that finds no tuple leaves feasibility open.
