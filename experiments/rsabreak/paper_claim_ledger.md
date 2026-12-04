# Claim ledger for *Which witnesses can be recovered efficiently?*

The identifiers below are local to this experiment. Each entry records the terms of the claim and who performed the check. [Research notes](paper.md)

## RSB-01 · When a report preserves an answer

- **Statement** On the attained reports, an answer factors through the report exactly when all inputs with that report have the same answer. On a finite table, one can define the decoder by reading the common answer of each group.
- **Holds On (Terms)** Fix the input set, report and requested answer. For the least extra tag alphabet, allow the encoder to see the original input and measure cost in distinct tag symbols.
- **Discharges / Extends** Locally checked all eight Boolean triples. Four satisfy the named test $a\ne b$ and six satisfy the mixed-triple test. The mixed group has two distinct named answers, so two tag symbols are necessary and sufficient. The two values of $[a\ne b]$ attain the bound.
- **Counterexamples / Excluded Scope** Countermodel: $(0,1,0)$ and $(0,0,1)$ both report mixed. Their named answers are true and false. This obstructs recovering the named answer after erasure. On MUB seed 2312, the archive records the opposite outcome for the leaf question. Bit three suffices on the 16 leaves, while leaf `0010` contains both pattern verdicts.
- **Lean / Rust / Receipt Pointers** The atlas gives the finite descent statement and tag bound. The Zed specification defines the two observations. The MUB counts come from its saved receipt. [Band 007, lines 28–46](https://github.com/dbccpage/omega_codex/blob/0940bd3db60cc63238d1ea799c904c1b18b9e12e/atlas/archive/007_computation_and_information/README.md#L28-L46) · [Zed rules](https://github.com/dbccpage/omega_codex/blob/0940bd3db60cc63238d1ea799c904c1b18b9e12e/atlas/archive/007_computation_and_information/000_from_u0_to_computation/sat_solver/zed_witnessed_pairs/difference.zed) · [MUB receipt](https://github.com/dbccpage/omega_codex/blob/0940bd3db60cc63238d1ea799c904c1b18b9e12e/experiments/mub_derivations/kits/seed-2312-fixed-cap/leaf-projection.json)

## RSB-02 · What the SAT checks cover

- **Statement** Exactly 376 of the 1,024 simple labelled five-vertex graphs admit a Boolean assignment that differs across every edge. The other 648 have no such assignment.
- **Holds On (Terms)** Ten possible undirected edges, 32 vertex colourings, and named endpoints on every edge.
- **Discharges / Extends** Independent Python enumeration reproduced the archive counts. Separately, the archive records a Z3 assignment satisfying all 1,162 clauses of one 505-variable benchmark formula. The 22 Frobenius timing rows have a different source, the benchmark author.
- **Counterexamples / Excluded Scope** Four Kissat timeouts each incur a 30-second PAR-2 charge. The score leaves their completion times unknown. The five-vertex enumeration leaves larger graphs and conjunctions of erased triples outside its measured sample.
- **Lean / Rust / Receipt Pointers** The enumeration is included in the paper. Omega’s SAT review identifies the Rust replay, benchmark inputs, solver version and scoring rule. [Python check](paper.md#testing-the-sn-criterion-on-named-witnesses) · [SAT review](https://github.com/dbccpage/omega_codex/blob/0940bd3db60cc63238d1ea799c904c1b18b9e12e/atlas/archive/007_computation_and_information/000_from_u0_to_computation/sat_solver/README.md#L5-L26)

## RSB-03 · What the four lattice papers establish on their terms

- **Statement** Paper 1 gives a quasi-polynomial quantum bound on a structured Module-LWE family. Paper 2 reduces approximate search SVP to several oracle problems. Paper 3 derives a short dual vector from a supplied distinguisher. Paper 4 gives a classical conditional security reduction for parametrized Regev encryption.
- **Holds On (Terms)** Paper 1 specifies rank, degree, modulus, noise and exceptional matrices. Paper 2 specifies approximation factor, oracle and machine model. Paper 3 requires coherent circuit access and a lower bound on distinguishing advantage. Paper 4 specifies gap, LWE dimension, modulus and noise.
- **Discharges / Extends** The paper table records the direction, output and relevant resource for each result. Only reading and file-identity checks were performed here. Upstream reports comparator checks using `propext`, `Classical.choice` and `Quot.sound`.
- **Counterexamples / Excluded Scope** Setting degree equal to original bit length $L$ in the fixed-rank bound $2^{C(\log d)^2}$ gives $L^{C\log L}$ for base-two logs. That bound alone cannot certify polynomial time. A general classical factoring reduction remains open in this experiment.
- **Lean / Rust / Receipt Pointers** [Paper 1](docs/01-quasi-polynomial-quantum-algorithms.pdf) · [Paper 2](docs/02-search-svp-to-sis-and-lwe.pdf) · [Paper 3](docs/03-converse-of-the-dual-attack.pdf) · [Paper 4](docs/04-pke-from-gapsvp-classical.pdf) · [Upstream formal statements and check procedure](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices)

## RSB-04 · Companion complexity results

- **Statement** The ETH project reports a deterministic subexponential upper bound for counting 3-SAT assignments. VP–VNP reports superpolynomial arithmetic-circuit size for the Hamiltonian-cycle polynomial over every field and for the permanent in characteristic other than two.
- **Holds On (Terms)** The 3-SAT bound measures time in the number of variables under its formula encoding. The arithmetic bound measures gates computing the full polynomial over a specified field.
- **Discharges / Extends** Read the pinned Lean statements to identify the input representation, machine model and quantity bounded. These parameters would have to appear in any transfer to a new problem.
- **Counterexamples / Excluded Scope** A restricted evaluation can be cheap even when the full polynomial requires many gates. For example, the Hamiltonian-cycle polynomial at the all-zero matrix is zero for every positive size. This obstructs transferring the full-polynomial lower bound to that evaluation task.
- **Lean / Rust / Receipt Pointers** [ETH statements](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/eth/MainResults.lean) · [VP–VNP statements](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Statement.lean#L34-L58)

## RSB-05 · Open question about efficient recovery

- **Statement** Can a uniform classical algorithm recover the smaller factor of every product of two distinct primes in polynomial time in the binary input length $L$?
- **Holds On (Terms)** Public input $N$ in binary, promised family, exact output, and end-to-end bit cost. A randomized proposal must also state its success guarantee.
- **Discharges / Extends** The descent test can falsify a proposed report before anyone invests in a decoder. A positive result would still need a construction and a time bound for both report and decoder.
- **Counterexamples / Excluded Scope** The six-bit inputs 35 and 39 have different smaller factors, 5 and 3. This obstructs length alone as the report. Keeping $N$ itself passes descent and leaves the original computation to the decoder. Both examples were checked locally. The classical question remains open.
- **Lean / Rust / Receipt Pointers** The notebook contains the arithmetic examples and input-length analysis. Shor supplies the quantum baseline. [Resource analysis](paper.md#where-a-polynomial-time-claim-would-have-to-earn-its-exponent) · [Shor](https://arxiv.org/abs/quant-ph/9508027)

## RSB-06 · Torus readout and factor recovery

- **Statement** On the stated 2×2 torus, two loop parities distinguish the four zero-syndrome classes. A semiprime's input fixes its sorted prime factors. The work required to find them is a separate quantity.
- **Holds On (Terms)** The torus task identifies edge records modulo vertex coboundaries and costs extra information in binary positions. Factoring uses uniform classical algorithms, binary input, exact prime output and total bit operations, with expected runtime stated for randomized algorithms.
- **Discharges / Extends** The independent finite replay enumerates all 256 records and verifies four classes and their loop labels. The Cogentic theorem states an expected $L_N[1/3,105]$ upper bound on a Las Vegas machine. The local ISP copy gives a source for studying witness depth under finite-dimensional extensions.
- **Counterexamples / Excluded Scope** countermodel: distinct closed torus classes have identical zero face readings. obstructs: deciding the class from those readings alone. Conversely, retaining all bits of $N$ fixes the factors as a mathematical function without giving a polynomial-time decoder. An upper runtime bound does not establish a lower bound on factoring.
- **Lean / Rust / Receipt Pointers** [Torus replay](code/tests/torus_readout.py) · [Rust syndrome test](../../code/rust/tests/tfqm_majorana/majorana_syndrome_readout.rs) · [Cogentic theorem and terms](../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/dag/derivations/google_cogentic_review.md#integer-factorization) · [ISP source](isp-hilbert-spaces/README.md). No new Lean theorem is claimed.

### RSB-07

- **Statement** Exact quantum factoring over $\{ \mathrm{NOT}, \mathrm{CNOT}, \mathrm{Toffoli}, H, S \}$ avoids continuous $U(1)$ phase gates by operating inside $\mathbb{Z}[i, 1/\sqrt{2}]$ with exact shift-overlap identity $\langle\chi|T_D|\chi\rangle = g(D/Q)$, dyadic probability completion, and probability-$1$ amplitude reflection from quarter-success states, whereas `ZeroSumFree` carriers (`Nat`/`Bool`, `DER-44992`) cannot execute signed or complex cancellation.
- **Holds On (Terms)** Finite registers of size $Q = 4M$ ($M \ge 1$) with phase ramp $i^{\lfloor 4y/Q \rfloor}$ (`279-01` Eq. (2)–(3)); orthogonal split $\psi = g + b$ with $b = 3g$ (Eq. (28)); dyadic integer parameters $A \cdot C \cdot 2^W + R \cdot 2^W = z \cdot 2^W$ (Lemma 5.1); zero-sum-free addition/disjunction for `Nat`/`Bool`.
- **Discharges / Extends** Mechanizes the finite algebraic kernel of [279-01.pdf](../openai_math_review/papers/279-01.pdf) Lemma 3.2, Lemma 5.1, and Eq. (28), and sharpens `TFQ-0006` Import #3 across [TFQM §9.4](../../atlas/archive/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/paper.md#94-containerless-frontier-factoring-majorana-readouts-fermion-signs-and-absolute-limits).
- **Counterexamples / Excluded Scope** countermodel: non-quarter weights $b \ne 3g$ (for instance $p = 1/3$ giving target probability $25/27 < 1$) retain nonzero non-target amplitude under single reflection. obstructs: claiming exact probability-1 reflection outside the $1/4$ mass condition, or treating a uniform quantum circuit as a classical algorithm. Upstream analytical bounds and Appendix A primality in `279-01` remain Supplied.
- **Lean / Rust / Receipt Pointers** [`openai_279_lemma32_exact`, `openai_279_exact_quarter_amplification`, `openai_279_non_quarter_residual`, `openai_279_lemma51_dyadic_completion`, `nat_zero_sum_free_no_cancel`, `bool_or_zero_sum_free`](lean4/ContainerlessFactoringKernel.lean) · [`containerless_frontier_checks.py`](code/tests/containerless_frontier_checks.py).

### RSB-08

- **Statement** Over composite moduli $N = pq$, any congruent pair $r \equiv 1 \pmod p$, $r \equiv -1 \pmod q$ ($p, q > 1$, $q$ odd) gives a nontrivial root $r^2 \equiv 1 \pmod{pq}$ that splits $N$ via $1 < \gcd(r - 1, pq) = p < pq$, and even tournament size $N = 2k \ge 2$ fails divisibility $2k \nmid k(2k - 1)$ (`142-01` Prop. 2.3), while the main complexity theorem of `142-01` remains externally dependent on companion `[21], Theorem 1.2` and GRH/auxiliary primes for Theorem 1.2.
- **Holds On (Terms)** Positive integers $p, q, r$ with $p > 1$, $q > 1$, $\gcd(2, q) = 1$, $r \ge 1$, $p \mid (r - 1)$, $q \mid (r + 1)$; even $N = 2k$ ($k \ge 1$).
- **Discharges / Extends** Formalizes the ring-lifting splitting wall and Prop. 2.3 orientation obstruction extracted from [142-01.pdf](../openai_math_review/papers/142-01.pdf).
- **Counterexamples / Excluded Scope** countermodel: prime moduli $p \in \{17, 19, 23\}$ admit no nontrivial square roots of unity in $\mathbb{Z}/p\mathbb{Z}$, and odd $N = 3$ satisfies $3 \mid 3(3 - 1)/2$. obstructs: assuming composite ring-lifting behaves as an integral domain or applying the Prop. 2.3 obstruction to odd $N$; `[21], Theorem 1.2` Hecke estimates remain unverified external dependencies.
- **Lean / Rust / Receipt Pointers** [`ring_lifting_nontrivial_sqrt_splits`, `openai_142_even_degree_orientation_obstruction`, `openai_142_odd_degree_orientation_divisible`](lean4/ContainerlessFactoringKernel.lean) · [`containerless_frontier_checks.py`](code/tests/containerless_frontier_checks.py).

### RSB-09

- **Statement** The bounded linear-measurement check $c(\zeta) = \zeta_0 - \zeta_1 - \zeta_2 + \zeta_{12}$ enforces the separation form of `378-01` Remark 4.4, and the $\ell = 2$ Beigel–Tarui polynomial $p_2(y) = (1 - y) + (2y - 1)y(y - 1)$ plus $V^2$-truncation preserve parity products modulo $4$, while the full `378-01` `#k-SAT` contraction algorithm still leaves factoring at $\ge 2^{\Omega(L/\sqrt{\log L})}$ due to $\Omega(L)$ carry-chain output locality.
- **Holds On (Terms)** Exact integers $y, y_1, y_2, z_0, z_1, z_2, z_{12}, T$ for the algebraic identities; full `378-01` Theorem 1.1 runtime and $2^{o(n)}$ transfer bounds depend on supplied upstream proof verification in [378-01.pdf](../openai_math_review/papers/378-01.pdf).
- **Discharges / Extends** Mechanizes the finite algebraic identities of `378-01` Remark 4.4 and Lemma 5.1/5.2 ($\ell = 2$) and pins the factoring locality ceiling ($L_N[1/3, 105]$ comparison).
- **Counterexamples / Excluded Scope** countermodel: at $(y_1, y_2) = (2, 2)$, $p_2(2)^2 \equiv 1 \pmod 8$ whereas the $V^2$-truncated polynomial gives $-11 \equiv 5 \pmod 8$. obstructs: lifting the $\ell = 2$ truncation modulo $4$ to modulo $8$, transferring $2^{o(n)}$ via general poly-reductions, or extracting classical polynomial-time factoring from subexponential `#k-SAT`.
- **Lean / Rust / Receipt Pointers** [`openai_378_remark44_separation`, `openai_378_lemma51_p2_mod4`, `openai_378_lemma52_trunc2_mod4`](lean4/ContainerlessFactoringKernel.lean) · [`containerless_frontier_checks.py`](code/tests/containerless_frontier_checks.py).

### RSB-10

- **Statement** Containerless witness quotients and finite cochain repairs do not yield uniform complexity separations: `OWE-51` (`P != NP`) requires clearing Relativization (`DER-44987`), Algebrization, Natural Proofs, and Shortcut Evasion (`DER-44990`), and any classical superpolynomial RSA lower bound is strictly harder than `OWE-51` since integer factoring belongs to $\mathsf{NP} \cap \mathsf{coNP} \cap \mathsf{BQP}$.
- **Holds On (Terms)** Uniform Turing-machine / circuit families over unrestricted input lengths vs fixed finite `Terms`-indexed witness models.
- **Discharges / Extends** Sets the explicit absolute boundary for [experiments/rsabreak](paper.md) and reconciles the four-target frontier with [Majorana limits](../../atlas/archive/006_quantum_mechanics_and_gravity/005_majorana/README.md) and [TFQM §9.4](../../atlas/archive/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/paper.md#94-containerless-frontier-factoring-majorana-readouts-fermion-signs-and-absolute-limits).
- **Counterexamples / Excluded Scope** countermodel: retaining all bits of $N = pq$ determines factors information-theoretically without supplying a polynomial decoder, and an instance-by-instance `Phi_1` witness bound does not bypass natural-proof or shortcut-evasion barriers. obstructs: promoting finite-witness lower bounds or upper runtime bounds (`279-01`, `142-01`, `378-01`, Cogentic) into classical hardness proofs for RSA.
- **Lean / Rust / Receipt Pointers** [ContainerlessFactoringKernel.lean](lean4/ContainerlessFactoringKernel.lean) · [MajoranaReadoutObstructions.lean](../../atlas/archive/006_quantum_mechanics_and_gravity/005_majorana/lean4/MajoranaReadoutObstructions.lean) · [ContainerlessSignPushforward.lean](../../atlas/archive/006_quantum_mechanics_and_gravity/004_sign_problem_fermions/lean4/ContainerlessSignPushforward.lean) · [`containerless_frontier_checks.py`](code/tests/containerless_frontier_checks.py).
