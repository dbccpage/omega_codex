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
