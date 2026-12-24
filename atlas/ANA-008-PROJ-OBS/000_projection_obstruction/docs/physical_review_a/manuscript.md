# Bond-sign information in the short-time purity of Ising cuts

Jeremy H. Carroll

Draft for *Physical Review A*. This article develops the cut-entropy calculation of *Projection Obstruction for Factorized States*. [Source manuscript, §6.6](../../projection_obstruction.md)

## Abstract

For $X$-polarized spins evolving under commuting Ising couplings, we prove that changing bond signs at fixed magnitudes first affects the purity series at the length of the shortest cut cycle whose sign product changes, provided the contributions at that order do not cancel. We give the signed coefficient and an exact formula on alternating rings. A square and a hexagon distinguish the two bond-sign classes at fourth and sixth order, with signed purity gaps of $1/8$ and $-1/32$ at $\theta=\pi/8$. Integer calculations reproduce both gaps. For the square, a two-copy Qiskit Aer circuit gave a gap of $0.12519$ with simultaneous 95% interval $[0.11102,0.13937]$ under ideal gates and readout. A synthetic noise sweep resolves the square gap in five of six settings.

## I. Research question and short-time cut entropy

Which bond-sign information is visible in the early-time entanglement of an Ising cut? Vertex switching can change individual bond signs without changing any reduced spectrum. A useful invariant must therefore distinguish cycle products. We identify the first possible time order at which purity detects such a change, its weighted coefficient, and the generic condition for attaining that order. The ring examples separate this algebraic detectability from the statistical cost of a two-copy measurement.


Let $H=J\sum_{uv} w_{uv} Z_u Z_v$ on a finite simple graph, with $J>0$, real dimensionless weights $w_e$, and initial state $|+\rangle^{\otimes N}$. Write $\theta=Jt/\hbar$ and let $\mathcal E$ be the edges crossing a fixed bipartition $A|B$. Because the interactions commute, the unitaries formed from edges within either side preserve the purity of the cut. For the cross interactions, tracing out $B$ and taking the squared modulus of the matrix entries of $\rho_A$ gives

$$
P_A(\theta)=\operatorname{Tr}\rho_A^2=\mathbb E\cos(\theta W),\qquad
W=\sum_{uv\in\mathcal E} w_{uv}(x_u-x'_u)(y_v-y'_v).
$$

The four sign strings $x,x'$ on $A$ and $y,y'$ on $B$ are independent and uniform, with each cut edge written $uv$ for $u\in A$ and $v\in B$. A spin difference has second moment $2$ and fourth moment $8$. In $\mathbb E W^4$, surviving terms have one edge repeated four times, two edges each repeated twice, or four distinct edges forming a four-cycle. Dividing these contributions by $4!$ gives $8w_e^4/3$, $4w_e^2w_f^2$ for disjoint edges or $8w_e^2w_f^2$ for adjacent edges, and $16\prod_{e\in C}w_e$ for a four-cycle $C$. On expanding $S_2=-\ln P_A$, the square of the second-order purity term cancels the disjoint-pair contributions. The result is

$$
S_2(\theta)=2\theta^2\sum_{e\in\mathcal E}w_e^2-
\theta^4\left[
\frac23\sum_{e\in\mathcal E}w_e^4+
4\!\!\sum_{\substack{\{e,f\}\subset\mathcal E\\e\cap f\ne\varnothing}}\!w_e^2w_f^2+
16\sum_{C\ {\rm a\ four\text{-}cycle}}\prod_{e\in C}w_e
\right]+O(\theta^6).
$$

The cycle sum is over the bipartite graph of cut edges. The order-four term of the linear entropy $S_L=1-P_A$ has the same dependence on the bond signs. Exact graph-state reductions and the leading purity onset are established in Refs. [1–3]. De Simone, Capra, and Franzosi find motif terms in an expansion in the Katz propagation parameter for a different entanglement measure [4]. Here the duration of the Ising evolution is the expansion parameter, and the observable is bipartition purity.

## II. Shortest cycle that changes sign

Fix magnitudes $a_e>0$ and compare $w_e=a_e s_e$ with $w'_e=a_e s'_e$, where the signs take values in $\{-1,1\}$. Write $\sigma_s(C)=\prod_{e\in C}s_e$ for a simple cycle in the graph of cut edges. Conjugation by $X_v$ flips all signs at $v$ and preserves the initial state. It is local relative to the cut and preserves every cycle product [5].

Let $\ell$ be the length of the shortest simple cycle in the bipartite graph of cut edges whose sign product differs; bipartiteness makes $\ell$ even. If all cycle products agree, the purity functions agree at every time. Otherwise their Taylor coefficients agree below degree $\ell$, and

$$
P_s-P_{s'}=(-1)^{\ell/2}2^\ell\theta^\ell
\sum_{|C|=\ell}[\sigma_s(C)-\sigma_{s'}(C)]\prod_{e\in C}a_e
+O(\theta^{\ell+2}).
$$

Each unoriented simple cycle is counted once. The corresponding entropy difference $S_L(s')-S_L(s)$ is exactly $P_s-P_{s'}$. The difference $S_2(s')-S_2(s)$ has the same leading coefficient because $P_s(0)=P_{s'}(0)=1$. Oppositely signed contributions in the sum can cancel and postpone detection.

To prove the result, assign an edge multiplicity $m_e$ to each monomial in the order-$m$ moment of $W$. The moment is zero if any vertex has odd total multiplicity. In a surviving term, the odd-multiplicity edges form an even-degree subgraph. Removing cycles one at a time decomposes that subgraph into edge-disjoint simple cycles, and their sign products give the signing of the monomial. Each constituent cycle has length at most $m$. Thus a term can change only if its odd-multiplicity subgraph contains a changed cycle of length at most $m$. When $m=\ell$, the changed cycle occupies the entire term and each edge occurs once. The $\ell!$ permutations cancel the Taylor factorial, and the $\ell$ vertex second moments give $2^\ell$. The sign $(-1)^{\ell/2}$ comes from the cosine. When all cycle products agree, all moments agree and the purity functions, which are finite sums of cosines, are equal.

**Corollary (generic attainment of the first allowed order).** Fix the cut graph and two signings with a changed cycle of shortest length $\ell$, and vary all bond magnitudes independently over the positive orthant. The coefficient displayed above is a nonzero multiaffine polynomial in the magnitudes. Distinct unoriented simple cycles have distinct edge sets, hence distinct square-free monomials; every changed cycle contributes a nonzero coefficient. Its zero set is therefore a proper real algebraic set, of empty interior and Lebesgue measure zero. Off this set, the first differing Taylor order is exactly $\ell$. This does not assert noncancellation when the magnitudes are constrained to be equal or tied by a symmetry.

The parity step uses the familiar even-subgraph structure of Ising expansions [7]. Our result specifies its coefficient for the replicated spin-difference distribution that computes quantum cut purity. We make no claim of priority for the graph-state reduction, vertex-switching invariance, or even-subgraph expansion individually.

## III. Square and hexagon

Take an even ring $C_\ell$ with unit magnitudes and put alternating sites on opposite sides of the cut. Let $+$ denote all positive bonds and $-$ denote one negative bond. Condition on the spin differences that are nonzero. At a nonzero site the difference is $2\varepsilon_v$ with $\varepsilon_v=\pm1$ equiprobably. Expanding the resulting product of $\cos(4\theta)+i s_e\varepsilon_u\varepsilon_v\sin(4\theta)$ on active edges leaves only even-degree selections after averaging over $\varepsilon$. For a single ring only the empty set and, when all sites are active, the complete ring survive. The latter event has probability $2^{-\ell}$. This gives the all-time difference

$$
P_+-P_- = (-1)^{\ell/2}2^{1-\ell}\sin^\ell(4\theta).
$$

| Alternating cut | First term of $P_+-P_-$ | $P_+(\pi/8)$ | $P_-(\pi/8)$ | $P_+-P_-$ at $\pi/8$ |
| --- | ---: | ---: | ---: | ---: |
| Four-spin square | $32\theta^4$ | $1/2$ | $3/8$ | $1/8$ |
| Six-spin hexagon | $-128\theta^6$ | $17/64$ | $19/64$ | $-1/32$ |

![](cycle_comparison.pdf){width=90%}

Figure 1. The comparison preserves the cut, all coupling magnitudes and the initial state. Negating the dashed bond changes the sole loop sign. The square gap is positive and begins at fourth order; the hexagon gap is negative and begins at sixth order. Curves show the exact formula, not sampled outcomes.

The hexagon also agrees through fourth order, and the signed gap reverses direction. We checked both rows by counting integer phase differences for the Taylor coefficients and contracting the reduced density matrix independently at $\pi/8$. The second calculation uses exact Gaussian integers. For any fixed signing, cycling around the ring gives a fixed parity of negative edge energies, so energy differences are multiples of four and the reduced matrix entries are sums of fourth roots of unity times a common normalization. A vertex flip gives a second positive-loop control on each ring. [Python check](../../code/signed_cut_purity.py) · [Local exact receipt](../republication_evidence/signed_cut_receipt.json)

## IV. Two-copy square circuit and noise study

The simulator uses the equivalent square labels $A=\{0,1\}$ and $B=\{2,3\}$. We prepared two copies of the square state with one Hadamard per spin followed by $R_{ZZ}(2s_e\theta)$ for each bond. The Bell analyzer acts on each pair of corresponding $A$ qubits across the copies. A CNOT and a Hadamard on its control map the antisymmetric Bell state to the two-bit outcome $11$. We assign $-1$ to $11$ and $+1$ to the other outcomes. The product of the two pair scores estimates the subsystem SWAP on $A$ [6]. On ideal measurements of independent copies its mean equals $P_A$.

We ran all three sign cases at six noise settings on the Brev instance `brev-7mwgam9ne` using Qiskit Aer 0.17.2 in CPU density-matrix mode. The run used 262,144 shots per circuit, for 4,718,592 shots in total, and took 6.77 s with an eight-thread limit. The noise strengths $p_1$ and $p_2$ are the one- and two-qubit depolarizing parameters in the convention $\mathcal D_p(\rho)=(1-p)\rho+pI/d$ on the affected subsystem. We apply the channels after every Hadamard and after every $R_{ZZ}$ or CNOT, respectively. Every measured bit has independent symmetric flip probability $q$. These parameters define the synthetic noise sweep.

For each condition we computed reference values by density-matrix evolution and explicit averaging over readout flips. The references are the prepared-state purity and the expected Bell score before and after readout. Differences between these stages isolate the effects of Bell gates and readout, and the deviation from the ideal purity gap isolates the effect of preparation noise. The finite-shot deviation is the sampled score difference minus the expected score difference under the noise model. The table's intervals use a union bound over the 18 score means. The Hoeffding radius for each mean is $\sqrt{2\ln(36/0.05)/262144}=0.0070849$, giving a radius of $0.0141698$ for the difference. The interval endpoints are rounded outward.

The settings A–F have $(p_1,p_2,q)$ equal to $(0,0,0)$, $(0.001,0.002,0.005)$, $(0.005,0.01,0.02)$, $(0.015,0.03,0.05)$, $(0.04,0.08,0.10)$, and $(0.10,0.20,0.15)$, respectively.

| Setting | Prepared gap | Noisy score gap | Sampled gap | Joint 95% interval |
| ------- | -----------------: | --------------------: | -----------------: | --------------------------------- |
| A | 0.12500 | 0.12500 | 0.12519 | [0.11102, 0.13937] |
| B | 0.12252 | 0.11818 | 0.12004 | [0.10587, 0.13422] |
| C | 0.11305 | 0.09714 | 0.09863 | [0.08445, 0.11280] |
| D | 0.09222 | 0.06171 | 0.05982 | [0.04565, 0.07400] |
| E | 0.05449 | 0.02231 | 0.02335 | [0.00917, 0.03752] |
| F | 0.01376 | 0.00260 | 0.00357 | [−0.01060, 0.01775] |

At the strongest setting with a positive lower confidence bound, preparation, Bell gates, and readout reduced the ideal gap by $0.07051$, $0.01199$, and $0.02020$, respectively. The measured gap exceeded the expected noisy score difference by $0.00104$, with estimated shot standard error $0.00262$. Across the six settings the sampled differences between the gauge-equivalent positive controls remained within $0.00541$ of zero. The model gives zero for those control differences up to numerical precision. With preparation noise, subsystem purity reflects both correlations and local mixedness.

The run record includes the reference values, shot errors, noise contributions, seed schedule, software versions, file hashes, and all four-bit Bell outcome counts. The command below reproduces the study in the recorded environment. [Brev receipt](bond_sign_swap_receipt.json) · [Raw counts](bond_sign_swap_counts.json) · [Simulation program](../../code/republication/bond_sign_swap.py)

~~~sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=8 python code/republication/bond_sign_swap.py results
~~~

## V. Measurement cost and limitations

For an alternating ring the peak signal magnitude is $\Delta_\ell=2^{1-\ell}$. Consider just the two sign cases with $N$ independent shots per case and a score in $[-1,1]$. A union bound over these two means gives a gap interval with halfwidth

$$
r_N=2\sqrt{2\ln(4/\alpha)/N}
$$

and simultaneous coverage at least $1-\alpha$. Thus $N\ge32\ln(4/\alpha)/\Delta_\ell^2$ makes that halfwidth at most half the ideal peak gap. At $\alpha=0.05$ the design requires 8,975 shots per sign for the square and 143,591 for the hexagon. These are prospective ideal shot budgets, separate from the 18-mean noise study. The factor of sixteen follows from the fourfold reduction in signal. More generally this sufficient Hoeffding design scales as $4^\ell$ at fixed relative width and confidence. It is not a lower bound on all measurement protocols, and it does not enclose systematic gate or readout errors.

The shortest-cycle order is a structural visibility threshold, not a promise of a robust experimental signal. Several changed cycles can cancel at equal magnitudes, and longer rings have smaller peak gaps. The generic corollary permits independently varying positive magnitudes; a constrained experimental family must be checked separately. The present square data are classical density-matrix simulations with a declared noise model. The hexagon evidence is exact ideal arithmetic, without a noisy six-spin run or quantum-hardware measurement. Under preparation noise, purity also responds to local mixedness and cannot alone be interpreted as entanglement.

These results suggest using the shortest changed cycle and its weighted coefficient to select small, distinguishable test instances before allocating shots. They do not imply that larger qubit counts necessarily produce stronger evidence. The companion monograph treats a different observation limit: pair marginals can agree with a product state even when larger-support observables separate every site-product description.

## VI. One preparation per chordless basis cycle

Equal bond magnitudes can cancel several cycles of the same length, so the all-$|+\rangle$ purity need not separate every switching class. The Hamiltonian, the cut, the purity measurement, and the evolution time may stay fixed. The preparation need not.

Prepare $|+\rangle$ on one chordless cycle $C$ of the cut graph and $|0\rangle$ on every other spin, with $Z|0\rangle=|0\rangle$. A bond with both ends frozen contributes a global phase. A bond with one end frozen acts as $Z$ on the active end, because the frozen spin is a $Z$ eigenstate. That factor is a one-site unitary. A bond with both ends inside one side of the cut is a unitary on that side, whether or not those spins are active. The remaining active bonds are the edges of $C$ precisely because $C$ is chordless in the cut graph. The measured cut purity is therefore the purity of the isolated cycle. Bonds lying inside either side do not change that purity, so this measurement does not read their signs.

For an isolated alternating ring with positive magnitudes $a_e$ and cycle sign $\sigma$, condition on the vertices whose spin differences are nonzero and expand $\prod_e\bigl(\cos(4a_e\theta)+i s_e\varepsilon_u\varepsilon_v\sin(4a_e\theta)\bigr)$ as in §III. On a ring, the empty selection and the full cycle are the only even subgraphs. The empty selection is independent of the signs. The full cycle survives only when every vertex is active, an event of probability $2^{-\ell}$. Its contribution to the expectation is $2^{-\ell}(-1)^{\ell/2}\sigma\prod_{e\in C}\sin(4a_e\theta)$: each selected edge supplies its own sine, the product of the Rademacher signs around the ring is $1$, and $i^\ell=(-1)^{\ell/2}$ for even $\ell$. This is the §III expansion with one factor per magnitude. The two cycle signs therefore differ by
$$
P_+(\theta)-P_-(\theta)=(-1)^{\ell/2}2^{1-\ell}\prod_{e\in C}\sin(4a_e\theta).
$$
For unit magnitudes this is the formula already displayed in §III. If $a_e>0$ and $0<4a_e\theta<\pi$ for every edge of $C$, every sine is positive, so the two cycle signs have different purities at that common time. The inequality is sufficient for a nonzero gap. It is not necessary for every later time, and a time at which one sine vanishes can make the two purities agree even though the signs differ.

A simple cycle that uses a chord is the symmetric difference of the two strictly shorter simple cycles formed by that chord. By induction on length, every simple cycle is a symmetric difference of chordless cycles. Taking the cycle space to be the $\mathrm{GF}(2)$-span of the simple cycles, the chordless cycles span it, so some basis consists of chordless cycles. One preparation per basis cycle, at one $\theta>0$ small enough for every edge that appears, returns that cycle's sign product. For signs $\pm1$, deleting a repeated edge does not change the sign product. The sign product of a cycle written as a symmetric difference of basis cycles is therefore the product of those basis signs.

Section II records that conjugation by $X_v$ preserves every cycle product, and that agreeing cycle products make the purity functions agree at every time. It does not say that those signings are one switching class. That comparison is the following check on the cut graph. Write signs as exponents in $\{0,1\}$ and let $\delta$ be the difference of two signings whose cycle products agree, so $\delta$ sums to $0$ on every cycle. Choose a spanning forest and a root in each component, and let $\eta(v)$ be the sum of $\delta$ along the forest path from the root to $v$. On a forest edge this sum changes by the edge value, so that value equals $\eta(u)+\eta(v)$. Any other edge closes a cycle with those two paths; their shared prefix is counted twice and cancels, so the cycle sum equals the edge value plus $\eta(u)+\eta(v)$. That sum is $0$, and the edge value equals $\eta(u)+\eta(v)$. Switching the vertices where $\eta=1$ carries one signing onto the other. The measured basis signs therefore determine the switching class of the cut bonds. Internal signs remain outside the cut graph.

This recovers the switching class of the cut bonds for a known cut graph and known positive magnitudes. It does not recover signs inside either side. The basis is not unique, and the argument does not say that a single all-$|+\rangle$ preparation separates classes that cancel.

On $K_{2,3}$, label the parts $A=\{0,1\}$ and $B=\{2,3,4\}$ and take every bond magnitude equal to $1$. Vertex switching and the normalization that fixes every bond at vertex $0$, together with the bond $(1,2)$, leaves the two signs $s_{13}$ and $s_{14}$. The squares on $\{2,3\}$ and $\{2,4\}$ are a basis; their sign products are $s_{13}$ and $s_{14}$. Exact enumeration of the five-spin state at $\theta=\pi/8$ gives the cut purities below. The square columns equal the isolated four-spin values $1/2$ or $3/8$ according to that square's sign product, including the third square on $\{3,4\}$, whose sign is the product of the other two.

| $(s_{13},s_{14})$ | All $|+\rangle$ | Square $\{2,3\}$ | Square $\{2,4\}$ |
| --- | ---: | ---: | ---: |
| $(+,+)$ | $7/16$ | $1/2$ | $1/2$ |
| $(+,-)$ | $5/16$ | $1/2$ | $3/8$ |
| $(-,+)$ | $5/16$ | $3/8$ | $1/2$ |
| $(-,-)$ | $5/16$ | $3/8$ | $3/8$ |

Three of the four classes share the all-$|+\rangle$ value $5/16$. The two basis preparations separate all four classes on this graph, at this angle, with these equal magnitudes. That is one checked table, not a survey of cut graphs. [Enumeration](../../code/optimal_observable.py) · [Tests](../../code/tests/test_optimal_observable.py)

## Data availability

The accompanying *Projection Obstruction* v6.9.26 archive contains the Python source, exact receipts, raw Bell counts, noise parameters and confidence calculations for the checks in §§I–V. Its concept record is [Zenodo 10.5281/zenodo.18896776](https://doi.org/10.5281/zenodo.18896776); the exact version is identified by the archive checksum distributed with this manuscript. The version-specific DOI must be assigned by the repository at deposit. Replay commands and evidence boundaries are in the [package guide](../../README.md). The §VI enumeration and the optimal-coefficient checks are in this working tree and are not in that deposit. All reported runs are simulations or exact finite calculations.

## Acknowledgments and AI-use disclosure

No external funding. OpenAI ChatGPT and Codex assisted with mathematical exploration, proof drafting and checking, Python implementations and tests, experiment design, manuscript editing and release verification. The work was not performed by a fully integrated autonomous engine. Model responses are not evidence of experimental outcomes or proof certificates. The human author retains responsibility for the claims and interpretation.

## References

1. L. Hartmann, J. Calsamiglia, W. Dür, and H. J. Briegel, "Weighted graph states and applications to spin chains, lattices and gases," *J. Phys. B* **40**, S1–S44 (2007). [DOI](https://doi.org/10.1088/0953-4075/40/9/S01)
2. I.-S. Yang, "The entanglement timescale," *Phys. Rev. D* **97**, 066008 (2018). [DOI](https://doi.org/10.1103/PhysRevD.97.066008)
3. J. C. Cresswell, "Universal entanglement timescale for Rényi entropies," *Phys. Rev. A* **97**, 022317 (2018). [DOI](https://doi.org/10.1103/PhysRevA.97.022317)
4. L. De Simone, L. Capra, and R. Franzosi, “Entanglement Dynamics in Katz-Weighted Graph States” (2026). [arXiv:2609.20390](https://arxiv.org/abs/2609.20390)
5. F. Harary, "On the notion of balance of a signed graph," *Michigan Math. J.* **2**, 143–146 (1953). [DOI](https://doi.org/10.1307/mmj/1028989917)
6. D. Bluvstein et al., "A quantum processor based on coherent transport of entangled atom arrays," *Nature* **604**, 451–456 (2022). [DOI](https://doi.org/10.1038/s41586-022-04592-6)

7. H. Duminil-Copin, "Random currents expansion of the Ising model," review (2016), revised 2017. [arXiv:1607.06933](https://arxiv.org/abs/1607.06933)
