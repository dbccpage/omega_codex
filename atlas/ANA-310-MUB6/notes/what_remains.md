# Certify any positive global gap for any four bases in $\mathbb C^6$

**Statement.** Give one explicit rational $\delta>0$ and a checkable way to return a witness for **every** ordered quadruple of orthonormal bases $B_0,B_1,B_2,B_3$ in $\mathbb C^6$. For each input, return $0\le r<s<4$ and original column indices $0\le i,j<6$ such that

$$
\left|\,|\langle b_{r,i},b_{s,j}\rangle|^2-\tfrac16\,\right|>\delta.
$$

**Result on the published terms.** The order-three symmetry coverage for exact triples and Sun’s clock-invariant single-ray theorem imply that the 156-coordinate residual in the proof has no zero. Its integer coefficient bound supplies $\eta=10^{-6379\cdot 9^{156}}$ for arbitrary ordered quadruples. Scanning the 108 entries of the first three bases and the 18 entries against column zero of the fourth already suffices. An independent proof of positivity, or a direct exclusion of a fourth basis at an explicit tolerance, is still needed to remove reliance on the imported symmetry coverage. [Proof and indexed selector](../research/quantitative-gap/proof.md) · [Proof dependencies](../paper/dag/derivations_dag.md#q6-witness)

**Holds on (terms).** Each input basis is orthonormal. The same $\delta$ works for all inputs. Common unitary changes of coordinates preserve every squared overlap. If a proof permutes the bases or their columns, its witness must map back to the input order. [Machine-readable target](../paper/dag/derivations_dag.json)

**Discharges / extends.** For a quadruple $B$, let $D(B)$ be the largest of its $6\cdot36=216$ absolute discrepancies in the display. Set $\Delta_6=\min_{B\in U(6)^4}D(B)$. The minimum exists because $U(6)^4$ is compact and $D$ is continuous. A minimizer has value zero exactly when it is a MUB quartet. Thus qualitative nonexistence implies $\Delta_6>0$. Any independent proof must establish a particular rational $0<\delta<\Delta_6$ and recover a violating entry. Given rigorous approximations to the input, one can refine enclosures for all 216 entries until one lower bound exceeds $\delta$. The strict inequality ensures termination under these terms.

**Counterexamples / excluded scope.** **$1/40{,}000$ is a candidate to test globally.** The deposited bound applies when the references are the standard and Fourier-family bases and the other two bases are exactly unbiased to both. Five of the six pair discrepancies then vanish, so the witness must lie between the two completing bases. An exactly verified arbitrary quadruple with $D(B)\le 1/40{,}000$ would refute that candidate and leave smaller margins open. [Fourier theorem](../manuscripts/forced-rays/local-replacement/fourier-witness.md) · [Rust replay](../manuscripts/forced-rays/local-replacement/fourier-witness-replay.md)

**Lean / Rust / receipt pointers.** The bound above is proved on imported terms. The two independent routes below remain open. Either would suffice with full input coverage and a strict gap at original indices. [Dependency graph](../paper/dag/derivations_dag.md#goal-global-gap)

## A sharp benchmark for four direct tensor-product bases

**Statement.** The minimum of $D(B)$ over four direct tensor-product bases in $\mathbb C^2\otimes\mathbb C^3$ is $1/18$. In particular $\Delta_6\le 1/18$.

**Holds on (terms).** Use one common tensor factorization. Each basis $B_r$ consists of all six products of one qubit basis and one qutrit basis. The cost $D(B)$ uses all 216 cross-basis probabilities, as above.

**Discharges / extends.** Let $n_r\in\mathbb R^3$ be the four unit Bloch axes of the qubit bases. Their Gram matrix $G$ has trace four and rank at most three. Hence $\operatorname{tr}(G^2)\ge 16/3$. After subtracting the four diagonal squares, at least one off-diagonal entry has $|n_r\cdot n_s|\ge 1/3$. For that pair the largest qubit transition probability is $(1+|n_r\cdot n_s|)/2\ge 2/3$. Some qutrit transition probability is at least $1/3$ because each row sums to one. The Cartesian product includes the columns realizing both choices, so its probability is at least $2/9$, a discrepancy of at least $1/18$.

For equality choose the four axes $(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)$ divided by $\sqrt3$. Distinct axes have dot product $-1/3$, giving qubit probabilities $1/3$ and $2/3$. For the qutrit, take the coordinate basis and the three bases with columns $u_{a,b}(x)=3^{-1/2}\omega^{ax^2+bx}$, where $a,b,x\in\mathbb Z/3$ and $\omega=e^{2\pi i/3}$. For fixed $a$ the columns are orthonormal by Fourier orthogonality. For distinct $a,c$, square the modulus of the unnormalized overlap sum and group terms by $h=x-y$. The $h=0$ term contributes three. Each $h\ne0$ term sums to zero over $y$ because $2(a-c)h\ne0\bmod 3$. Thus every qutrit cross probability is $1/3$.

**Counterexamples / excluded scope.** This quadruple rules out a uniform *strict* discrepancy bound of $1/18$. The matching lower bound uses the independent choice of the two factor columns. For unrestricted bases this example gives the upper bound above. Feasibility at $1/40$ is the separate question below.

**Lean / Rust / receipt pointers.** GLM‑5.3 Flash suggested the product construction in its 5 December 2026 review. Each of the six basis pairs has two qubit outcomes of each overlap value across the four column pairs, repeated for all nine qutrit column pairs. Exact enumeration gives 108 probabilities of $1/9$ and 108 of $2/9$. The rank argument above supplies the minimum over the stated class. [Executable Rust replay](../research/quantitative-gap/direct-product-replay.md) · [Unrestricted target and witness](../research/quantitative-gap/proof.md)

## The fourth-basis obligation

Fix one explicit rational $\delta>0$. Take **every** ordered triple $T=(B_0,B_1,B_2)$ for which all 108 internal discrepancies are at most $\delta$. Form the set of unit vectors whose 18 readings against that triple are in the closed band,

$$
S_\delta(T)=\{x\in\mathbb C^6:\ \|x\|=1,\quad
\bigl|\,|\langle b_{r,i},x\rangle|^2-1/6\,\bigr|\le\delta
\quad(0\le r<3,\ 0\le i<6)\}.
$$

**Equivalent obligation at a chosen tolerance.** For every such $T$, $S_\delta(T)$ contains no six pairwise orthogonal unit vectors. This is equivalent to the global target at that same $\delta$. If the triple already violates the band, an internal entry is the witness. Otherwise six orthonormal columns of a fourth basis cannot all belong to $S_\delta(T)$, so some original column $j$ has a reading against an original $(r,i)$ with discrepancy strictly greater than $\delta$. Conversely, six orthogonal members of $S_\delta(T)$ would complete a quadruple with all 216 entries in the closed band. The scan above recovers the offending indices. Either proof route below can establish this statement.

At $\delta=1/40$, a uniform pure-state collision floor above $1/6+6\delta^2=409/2400$ would have excluded even one compatible vector. The exact triple $(R,H,K)$ disproves that sufficient bound. Its largest internal discrepancy is $14/591<1/40$, and an explicit state has collision cost below $409/2400$. One of that state's readings already misses $1/6$ by $31/1230>1/40$. The example leaves the fourth-basis obligation open at $1/40$ and the separate candidate $1/40{,}000$. [Matrices, state and exact Rust replay](approximate_triple_floor_counterexample.md)

For the 126-entry proof specifically, a sufficient replacement for the imported coverage is the following exact statement. Every exact complex MUB triple in dimension six has a common unitary $T$ of order three, with each cube root of unity of multiplicity two. It fixes the six rays of one basis individually and permutes the original rays of each other basis in two three-cycles. An independent proof of this statement would allow the same application of Sun’s theorem and the same explicit gap. A proof that excludes a whole fourth basis can instead use orthogonality among its six columns. [Clock obligation](../paper/dag/derivations_dag.md#q6-symmetry) · [Single-ray reduction](../research/quantitative-gap/proof.md)

## Route 1. Quantify landing among the six transitions

An exact quartet has six transitions $U_{rs}=B_r^*B_s$. One pair in a region with a local quartet exclusion suffices for the qualitative contradiction. The existing Lean lemma takes this landing as a term. The identities $U_{rs}U_{st}=U_{rt}$ also hold for arbitrary unitaries, so forcing a landing requires further bounds from near-unbiasedness. [Landing theorem](../manuscripts/forced-rays/local-replacement/region-pairs/QuartetLanding.lean#L5-L19)

Choose a proposed rational $\delta>0$ and assume all 216 discrepancies are at most $\delta$. Prove that one of the six pairs lands in a certified region under a common transformation applied to all four bases. Track the errors in the other two bases' completion conditions. On every region the proof can reach, certify that the local exclusion tolerates those errors and forces a discrepancy strictly above $\delta$. These incompatible inequalities give the global margin. Exact quartet landing alone gives qualitative nonexistence and the compactness argument above. It leaves the numerical tolerance to establish.

The 51-label reflected tile supplies a concrete local test. For the exact completion problem, supply the root arcs, full phase cover and clique masks, then interpret an omitted edge at the original column indices. Require the authentic fixture to pass and a correctly rehashed false one-label cover to fail at geometry. Any use for near-unbiased inputs needs a bound for their additional error. [Slice theorem](../../../../../fm/lean/Math/MUB/ReflectedSlices.lean#L254-L271) · [Indexed gap lemma](../manuscripts/forced-rays/local-replacement/ForcedRay.lean#L68-L85)

The WDP cochain search records missing triple-class coverage, transport, and basis gluing. Its exact functional replay uses a synthetic three-by-three example. A bound on physical overlaps would require a certificate relating the cochain residual to the four input bases. The implementation belongs to the separately licensed `engine_wdp` crate. [Cochain search](../../../../../code/rust/wdp/ddc/mub_cochain.rs#L1342-L1373) · [Crate terms](../../../../../code/rust/wdp/Cargo.toml)

## Route 2. Certify direct polynomial infeasibility

Apply the common unitary $B_0^*$, so $U_0=I$ and $U_1,U_2,U_3$ are unitary. Write each unknown entry in real and imaginary parts. For a proposed rational $\delta>0$, impose $U_k^*U_k=I$ for $k=1,2,3$ and the closed inequalities

$$
\tfrac16-\delta\ \le\ |(U_r^*U_s)_{ij}|^2\ \le\ \tfrac16+\delta
\qquad(0\le r<s<4,\quad 0\le i,j<6).
$$

These are polynomial constraints with rational coefficients. A checkable certificate that this system has no real solution establishes $D(B)>\delta$ everywhere, including the threshold boundary. Testing $1/40{,}000$ first gives a concrete question. A certified feasible tuple rules out that value and can guide the choice of a smaller rational. A numerical search that finds no tuple leaves feasibility open.

## Route architecture on the derivation graph

The checked graph ([derivations_dag.json](../paper/dag/derivations_dag.json), rendered in [derivations_dag.md](../paper/dag/derivations_dag.md)) enforces zero isolated nodes and a strict zero-import boundary on `GOAL-N6-EQ-3` and `GOAL-GLOBAL-GAP-LOCAL`. Completing any **one** of the six zero-import routes below closes `GOAL-EXH` (`OPEN_GATE`) and, together with `DAG-01`, discharges `GOAL-N6-EQ-3` (`TARGET`).

### Six complete zero-import routes to `GOAL-N6-EQ-3`

1. **Quantitative global discrepancy (`GOAL-GLOBAL-GAP-LOCAL`, `OPEN`)** — any one of three sub-routes suffices:
   - *Exact residual positivity (`Q6-WITNESS-LOCAL`, `OPEN`):* close `Q6-EXACT-POSITIVITY` (`OPEN_GATE`) by either (`Q6-CLOCK-POSITIVITY`) combining zero-import clock symmetry (`Q6-SYMMETRY` via `Q6-BSM6-LEMMA`, `NEXT-CT-3`, `MMVW-CONJ2-LOCAL`, or `OPT-J-1`) with a zero-import Lean mechanization of Sun Theorem 8.2 (`Q6-SUN-THEOREM-8-2`), OR (`Q6-ONE-RAY-TORUS`) ruling out coupled torus feasibility $|z|=|A^*z|=|B^*z|=\mathbf{1}$ directly (`IsUnbiasedQuadMatrix`), OR (`Q6-STRATA-ONE-RAY`) combining local classification (`NEXT-CT-3`) with Lean floors on $T_0$ and $T_1$.
   - *Quantitative ambient landing (`ROUTE-QUANTITATIVE-LANDING`, `OPEN`):* supply `QLAND-DELTABAND-COVERS` (`DeltaBandCoverCert` over all 725 Fourier–Diţă tiles + supplementary charts; depends on `NEXT-W-1`) together with `QLAND-APPROX-LANDING` (depends on `NEXT-RAY-COVER`).
   - *Direct polynomial infeasibility (`ROUTE-POLYNOMIAL-GAP`, `OPEN`):* certify no solution to the closed $\delta$-band system (testing $\delta = 1/40{,}000$, strictly inside $(0, 1/18)$ bounded by `BENCH-DIRECT-PRODUCT` and past `COUNTER-APPROX-TRIPLE-FLOOR` and `BARRIER-SOS-DEGREE-4`) via either `POLY-POSITIVSTELLENSATZ-HIGHER` (degree $\ge 6$ or projector-space) or `POLY-EXACT-CAD-OR-BB` (exact rational branch-and-bound / CAD).
2. **Local Fourier qualitative landing (`GOAL-LOCAL-FOURIER`, `OPEN`):** discharge `NEXT-RAY-COVER` and `NEXT-W-1` alongside `FOURIER-TRANSPORT` and `FOURIER-INDEX-GAP`.
3. **CWT topology and exact cover** (`GOAL-CT-CHAIN`, `OPEN`). The local `NEXT-CT-1` replay accounts for all 215 patterns of seed 2312 on the CWT enclosure terms. Independent construction of those bounds remains open. `NEXT-CT-2` covers all 2,775 seed records and 383,829 Fourier-shell leaves. `NEXT-CT-3` covers four-phase reconstruction, non-Tao connectedness, and chart coverage. [Seed 2312 derivation](../verification/kits/seed-2312-fixed-cap/pattern-derivation.md)
4. **MMVW Conjecture 2 & Szöllősi exact cover (`GOAL-MMVW-CHAIN`, `OPEN`):** formalize `MMVW-CONJ2-LOCAL` (Conjecture 2 + Proposition 4.2) and replay `MMVW-CONJ3-SZOLLOSI` across the closed Szöllősi two-circulant family.
5. **Direct $\mathcal{H}_6$ zero-float cover (`GOAL-OAI-DIRECT-CHAIN`, `OPEN`):** replace binary64/compiler assumptions with exact rational ball cover (`OAI-EXACT-SEED-COVER`) and exact quartet exclusion (`OAI-EXACT-QUARTET-EXCLUSION`).
6. **Jaswal backup classification (`GOAL-J-CHAIN`, `DEFERRED`):** formalize `J-CLOCK-ANALYTIC` and replay `OPT-J-1` (`DEFERRED`, 8,630 seed cover certificates).

### Method barriers recorded on the graph

- **`BARRIER-C0-C1-PROJECTION` (`VERIFIED`):** blocks $C^0$/$C^1$ subspace-only projections, C2 row quotients on $F_6$, $k=1$/$k=2$ Welch frame-potential conflations, and dimension-blind arguments refuted by char-0 $d=4,5$ controls.
- **`BARRIER-SOS-DEGREE-4` (`RECORDED`):** Sarkar (`arXiv:2606.13903`) excludes degree-4 vector-coordinate SoS refutations for arbitrary $(d, m)$.

### Imported / conditional witnesses, adjacent tracks, and custody records (outside `GOAL-N6-EQ-3`)

- **Imported / conditional witnesses:** `FOURIER-TRIPLE-CLASS`, `Q6-TRIPLES` (`IMPORTED`); `DAG-07` (`IMPORTED_AND_LOCAL`, OpenAI $N(6)\le 5$); `GOAL-FOURIER-N6` (`CONDITIONAL`); and `Q6-BOUND`, `Q6-WITNESS`, `GOAL-GLOBAL-GAP` (`PROVED_WITH_IMPORTED_RESULTS` on `ExactTripleClockTerms`).
- **Adjacent dimension / scalar tracks:** $\mathbb{H}^6$ (`H6-03` `OPEN`, `H6-MATRIX-REPLAY` `PARTIAL`); $d=10$ wall (`D10-01` `SCOPED`).
- **Refactoring & citation custody:** `REFAC-02` (`PARTIAL`), [literature_year_2025-12-08_to_2026-12-08.md](literature_year_2025-12-08_to_2026-12-08.md) (`LIT-YEAR-2025-12-08`), [omega_library_mub6_2026_12_08.md](omega_library_mub6_2026_12_08.md) (`LIB-OMEGA-2026-12-08`), and the `fugu-ultra-v2.0` note on `Q6-SYMMETRY` ([Citation](fugu_q6_symmetry_2026_12_09.md)).
