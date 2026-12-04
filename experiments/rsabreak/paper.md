# Which witnesses can be recovered efficiently?

Research notes · 4 December 2026 · [Claim ledger](paper_claim_ledger.md)

Given a public integer $N$ promised to be the product of two distinct primes, how much work does it take to recover its smaller prime factor? Let $L=\lfloor\log_2 N\rfloor+1$ be the input length. The open question in this notebook is whether a **uniform classical** algorithm can do this on general such inputs in time polynomial in $L$. A proposed factor is cheap to check by division. Finding it is a separate computational task. Factoring suffices to invert ordinary RSA, while a general reduction from factoring to an RSA-inversion oracle is a further claim. Shor already gives a polynomial-time **quantum** factoring algorithm. [Shor, *Polynomial-Time Algorithms for Prime Factorization and Discrete Logarithms on a Quantum Computer*](https://arxiv.org/abs/quant-ph/9508027)

## What the four lattice papers give us

Read each reduction arrow $A\le B$ as a promise to solve $A$ **given access to a solver for $B$**. Count the cost of supplying that solver, the quality of its answer, and the dimension of the instance it receives. The arrows in these four papers have lattice problems at their endpoints.

| Paper | Input and output | Term that matters for complexity |
| --- | --- | --- |
| 1. *Galactic quasi-polynomial quantum algorithms for integral and module lattices* | Among its results, a quantum algorithm recovers a short secret on the stated family of Module-LWE instances over power-of-two cyclotomic rings. The guarantee covers almost all matrices under specified noise and modulus bounds. | For module rank $r$ and degree $d$, one formal bound is $2^{O(r^8(\log d)^2)}$. Even for fixed $r$, the stated guarantee is quasi-polynomial in $d$. [PDF](docs/01-quasi-polynomial-quantum-algorithms.pdf) · [Precise quantifiers](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/P01/Cases.lean#L494-L499) |
| 2. *Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP* | An oracle for short integer relations (SIS) can be used classically to find an approximately shortest vector. A separate reduction uses an LWE solver quantumly. | Which oracle is supplied determines the machine model. The SIS norm bound and the LWE noise rate determine the respective approximation guarantees. [PDF, abstract and overview](docs/02-search-svp-to-sis-and-lwe.pdf) |
| 3. *A converse of the dual attack* | Given a basis, a noise width $\tau$, and coherent access to a circuit distinguishing Gaussian noise modulo the lattice from uniform with advantage at least $\delta$, Theorem A returns a nonzero short dual vector with probability at least $1/2$. | Its length bound is $C\sqrt n\log(2n/\delta)/\tau$. Runtime includes $1/\delta$, the circuit size, the precision and the input length. The output vector can be checked independently of the distinguisher. [PDF, Theorem A, p. 25](docs/03-converse-of-the-dual-attack.pdf) |
| 4. *Public-key encryption from GapSVP within Õ(n), classically* | A classical adaptive reduction uses decision LWE in dimension $kn$ to decide a promised shortest-vector-length gap in rank $n$. This gives a conditional security result for Regev encryption. | One overhead is $n^{O(1)}(\log n)^{O(k)}$ times a polynomial in the input length. The dimension increase, modulus and oracle cost belong in the account. [PDF, abstract and §1.1](docs/04-pke-from-gapsvp-classical.pdf) |

Paper 3 comes closest to the $S(n)$ question. An observable difference can furnish a checkable object, and the theorem prices the extraction. To use this as an argument about classical factoring, one would still need a suitable observation obtainable from the public input, a classical extraction argument, and a bound connecting its output to the requested factor. No such correspondence is established here.

## Testing the S(n) criterion on named witnesses

Archive band 007 distinguishes two questions about a readout $p$ and a task $Q$. First, is $Q$ constant on each set of inputs with the same $p$? If so, a decoder exists on the attained reports. Second, what does it cost to compute the report and evaluate that decoder? For example, taking $p(N)=N$ passes the first test for the smaller-factor task. It leaves the original cost question intact. Conversely, retaining only bit length loses an answer. The integers 35 and 39 both occupy six bits, while their smaller factors are 5 and 3. [Band 007, report descent and cost terms](https://github.com/dbccpage/omega_codex/blob/0940bd3db60cc63238d1ea799c904c1b18b9e12e/atlas/archive/007_computation_and_information/README.md#L24-L50)

The SAT folder supplies an example with only three bits. Its Zed rules distinguish a named pair $a\ne b$ from an erased triple reporting that both Boolean values occur. The assignments $(0,1,0)$ and $(0,0,1)$ both give a mixed triple. Only the first witnesses a difference at the named pair $(a,b)$. Across all eight assignments, four satisfy the named-pair test, two further assignments become positive after erasure, and two remain negative. For this task the smallest extra tag alphabet has two symbols. A one-symbol tag leaves those assignments indistinguishable. Recording one extra bit for whether $a$ differs from $b$ recovers the answer on all eight assignments. This measures the information needed when the encoder sees the original assignment. Once the assignment has been discarded, the mixed bit alone cannot supply the missing tag. [Original five-line Zed specification](https://github.com/dbccpage/omega_codex/blob/0940bd3db60cc63238d1ea799c904c1b18b9e12e/atlas/archive/007_computation_and_information/000_from_u0_to_computation/sat_solver/zed_witnessed_pairs/difference.zed)

The MUB seed gives a positive example of the same criterion. Across its 16 addresses, bit three recovers the recorded leaf verdict. Leaf `0010` still contains both 12 excluded and four classified patterns. Changing the question from the leaf verdict to the pattern verdict changes the information the reader needs. [Seed 2312 projection receipt](https://github.com/dbccpage/omega_codex/blob/0940bd3db60cc63238d1ea799c904c1b18b9e12e/experiments/mub_derivations/kits/seed-2312-fixed-cap/leaf-projection.json)

For a graph of named constraints, satisfying assignments are exactly the proper two-colourings. I independently enumerated the $2^{10}=1{,}024$ simple labelled graphs on five vertices against the 32 Boolean colourings. Exactly **376** graphs admit a colouring and **648** do not, matching the archive. The following standard Python check reproduces the count.

~~~python
from itertools import combinations, product

edges = list(combinations(range(5), 2))
colourings = list(product((0, 1), repeat=5))
count = sum(
    any(all(bits[u] != bits[v] for k, (u, v) in enumerate(edges) if mask >> k & 1)
        for bits in colourings)
    for mask in range(1 << len(edges))
)
assert (count, (1 << len(edges)) - count) == (376, 648)
~~~

The same SAT folder also reviews Frobenius. On 22 published Hamiltonian-cycle instances, the archived PAR-2 totals are 140.19 ms for Frobenius and 140,869.50 ms for Kissat. Four Kissat timeouts account for 120,000 ms. The timing runs belong to the benchmark author. Omega separately checked one 505-variable assignment against all 1,162 original clauses. A timing aggregate, a verified assignment, and an asymptotic runtime theorem answer three different questions. [SAT review, benchmark and Zed replay](https://github.com/dbccpage/omega_codex/blob/0940bd3db60cc63238d1ea799c904c1b18b9e12e/atlas/archive/007_computation_and_information/000_from_u0_to_computation/sat_solver/README.md#L5-L26)

## Where a polynomial-time claim would have to earn its exponent

**Substitute the original input length before drawing a conclusion.** Suppose a proposed transfer used Paper 1 at fixed rank and degree $d=d(L)$. To certify a polynomial bound from the displayed $2^{C(\log d)^2}$ term alone, one needs $(\log d)^2=O(\log L)$, in addition to paying for preprocessing, precision and recovery. Setting $d=L$ leaves the bound $L^{C\log L}$. The actual runtime could be smaller. That would require a sharper analysis. Coherent quantum access remains a separate resource even when the numeric bound fits.

**Read the two companion complexity results in their own models.** The ETH directory gives a deterministic counting algorithm for 3-SAT with a bound of $2^{O(v\log\log v/\sqrt{\log v})}$ for $v$ variables in the stated representation. Any proposed transfer must account for the number of variables and the encoded formula length as functions of $L$. The VP–VNP directory gives a superpolynomial arithmetic-circuit lower bound for the Hamiltonian-cycle polynomial over every field and the permanent outside characteristic two. This constrains an approach requiring a small circuit for the full polynomial. A restricted evaluation family or a Boolean computation is a different claim. [ETH statement](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/eth/MainResults.lean) · [VP–VNP statement](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Statement.lean#L34-L58)

**Research questions.** For any proposed compressed report, can we exhibit the smallest two inputs with one report and different required answers? If it passes that test on a stated family, can we construct its decoder and bound its runtime on the same family? If it relies on a measured bias, how do the construction cost, inverse advantage and precision scale? These are useful places to look for a theorem or a counterexample while the classical factoring question remains open.

## Source custody

The four PDFs in [docs](docs/) are the supplied copies of Anthropic’s November 2026 lattice papers. Each was compared byte-for-byte with its upload and matched by Git blob ID to revision `6bb031d7ecd6f25331359cd20e5d4333f389da9b`. The upstream project reports comparator proofs using `propext`, `Classical.choice`, and `Quot.sound`, and documents differences between printed and formal bounds. This notebook inspected those statements and performed the finite checks above. Independent kernel replay remains outside this slice. [Upstream project](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices) · [Formalization differences](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/docs/departures.md) · [License](docs/LICENSE) · [Notice](docs/NOTICE)

## Two loop readouts and computational work

On the 2×2 torus, face parities give the same all-zero report for 32 records in four vertex-coboundary classes. One horizontal and one vertical loop parity identify the class. The smallest tag alphabet has four values and the least fixed number of binary positions is two. This counts information for identifying a class once those loop readings are available. The [enumeration](code/tests/torus_readout.py) checks the finite model, and the [Majorana archive](../../atlas/archive/006_quantum_mechanics_and_gravity/005_majorana/README.md#a-zero-syndrome-and-two-loop-readings) records its terms.

For a semiprime $N=pq$ with $p\le q$, unique factorization fixes the answer given $N$. Its input length is $L=\lfloor\log_2 N\rfloor+1$. Whether one can recover the factors with a uniform classical polynomial-time algorithm remains open here. A proposed sequence of witness-producing steps must include the cost of constructing each observation and decoder, including unsuccessful searches, in the total bit cost.

Google's Cogentic paper states a uniform classical zero-error probabilistic algorithm with expected bit complexity $L_N[1/3,105]$, where $L_N[\alpha,c]=\exp((c+o(1))(\log N)^\alpha(\log\log N)^{1-\alpha})$. This upper bound is superpolynomial in $L$ and does not establish a runtime lower bound. Its announced theorem and proof dependencies require independent review. [Cogentic paper, Theorem 1.1](../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/sources/google_cogentic/integer_factorization/paper.pdf) · [Omega review](../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/dag/derivations/google_cogentic_review.md#integer-factorization)

The [invariant-subspace paper](isp-hilbert-spaces/paper.pdf) builds an operator through a tower of finite-dimensional stages. Its operator-theoretic construction supplies a comparison for how witnesses survive extensions. A reduction from factoring to that construction and a polynomial bound on producing a factor remain to be supplied. The [reading edition](isp-hilbert-spaces/omega-edition/README.md) also connects the witness-depth question with the MUB certificates.
