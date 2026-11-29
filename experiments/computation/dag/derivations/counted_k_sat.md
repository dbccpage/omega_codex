# How the external #SAT machine keeps the count

AuthorityEffect None

The two reviewed directories in Claude (Anthropic)'s ETH package have distinct jobs. `CountKSat` constructs a depth-first counting program and states exactly what the network evaluator and finite-alphabet host must provide. `ThmCount` obtains the single-machine rate of Theorem C from the package's Theorem D(b). Both directories use a fixed report of the number of satisfying assignments, encoded in \(n+1\) bits with the least significant bit first. The extra bit allows the value \(2^n\). The project has reviewed these external source files and their pinned imports. The independent local proofs below cover the indicated counting and representation steps. [Counting machine](https://github.com/anthropics/formal-math/tree/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/consequences/CountKSat) · [Theorem C](https://github.com/anthropics/formal-math/tree/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/consequences/ThmCount)

### Counting every assignment once

A branching rule selects a common group of literals, called the heart, from a family of clauses. The light child requires at least one heart literal to hold. The heavy child requires the remaining parts of those clauses and places the negation of every heart literal on a side list. This makes the two sets of satisfying assignments disjoint. The branch selector looks only at the main formula, so adding the side list preserves its sequence of branching choices. The authors credit Dell, Husfeldt, Marx, Taslaman and Wahlén for this counting modification.

A second operation serves a different purpose. The root includes \(x_i\lor\neg x_i\) on the side list for every declared variable. Each is always true. Keeping them through each leaf ensures the network representation can distinguish all assignments on the original domain. The network otherwise fixes absent variables to false. The walk adds the natural counts of these leaves. Its stepped-machine time bound is \(L(t+2)\) for \(L\) leaves each costing at most \(t\) steps, under its termination, stack-size and accumulator bounds. The host theorem separately prices the conversion to a multi-stack machine. A polynomial-time step does not bound the number of steps.

### Counting through a change in the input domain

The theorem-C wrapper adds four fresh variables, each constrained to true. Each model has one extension, so the count stays \(Z\). The new cube has \(16\) times as many points. After the wrapped machine runs, the last step drops the four highest bits of its padded output. For a comparison with our phase computation, preparing the padded assignment space uniformly changes the accepting fraction from \(Z/2^n\) to \(Z/2^{n+4}\). This is our consequence of the source's bijection.

The Omega polynomial-to-CNF compiler makes the same distinction visible without a fixed padding constant. A polynomial with \(m\) monomials has \(2m\) auxiliary bits in its compiled formula. The count of accepting assignments is preserved. Uniform preparation of the entire formula row dilutes the accepting fraction by \(2^{2m}\). For \(xyz\), there are seven accepting inputs out of eight before compilation and seven out of 32 afterwards. With positive phase assigned to acceptance, the two unnormalised return sums are \(6\) and \(-18\). Preparing only encoded rows would require a different preparation procedure. [Local general proof, source and finite native replay](phase_count.md)

### Which argument supplies the time bound?

D(b) gives one machine on its stated input representation for all widths \(k\ge1\) at \(n\ge4\). The wrapper specializes to \(k=3\) and pads the dimension, so its underlying machine always receives at least four variables. A rate comparison absorbs both the padding and polynomial simulation overhead and gives the claimed \(2^{O(n/(\log_2 n)^{1/20})}\) bound at \(n\ge2\). The separate implication in `CountKSat/EndLemmas` negates the package's counting ETH if a machine exists for every positive exponent. That implication alone need not choose the same machine for every exponent.

The source identifies three parts of the printed Appendix C sketch that lack a corresponding statement along its own route. They concern a bound for producing the sparse outputs with a polynomial independent of epsilon, invoking Theorem A(c) at each output, and deriving the claimed time by substituting the chosen epsilon. The code instead reaches Theorem C from D(b). The explicit sparsity bound on the outputs in `MEps` is separately proved. Relating the external host and its promised CNF encoding to the local U0-based machine, including simulation costs in both directions where required, remains open. [External source definitions and scope](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/consequences/ThmCount/Defs.lean)

### Source account

The external files carry Anthropic's Apache-2.0 notice. The source inventory binds the exact bytes and identifies each review. Direct imports are in the proof-package import ledger. [Source inventory](../../source_inventory.jsonl) · [Import ledger](external_package_imports.jsonl)

| Module | Role in the argument |
| --- | --- |
| `CountKSat/Defs` | Defines the disjoint branches, auxiliary clause list and root tautologies. The counting machine walks leaves, adds natural counts and writes n+1 low-first bits. |
| `CountKSat/EndLemmas` | Widens a valid time bound and negates CountETH_TM given a counting machine at each positive exponent. This implication allows the machine to depend on the exponent. |
| `CountKSat/Host` | Translates a stepped word-producing program with polynomial-time components into a finite-alphabet multi-stack machine with explicit simulation overhead. |
| `CountKSat/InOut` | Reads n from the unary prefix, decodes the fixed-width formula, and proves that replacing bounded indices by naturals continued by false preserves the count on n bits. |
| `CountKSat/Interfaces` | States the contracts for decoding, leaf counts, the side conditions on the network evaluator, disjoint branching, depth, stack size, output width and host simulation. |
| `CountKSat/Poly` | Certifies the root, branching rule, finite word output and stepped program operations as polynomial-time given certified ingredients. These are per-operation certificates. |
| `CountKSat/ProgC` | Preserves bounds on depth and side clauses, occurrence of all n variables and the sum over disjoint leaves. Uses explicit thresholds and a binomial leaf bound. |
| `CountKSat/StepCount` | Partitions the parent assignments by the truth of the heart. Negating every heart literal on the heavy branch removes double counting. Root tautologies preserve the count. |
| `CountKSat/Top/Count` | Bounds the count by 2^n, proves an empty clause forces zero models and identifies the n+1-bit output word. |
| `CountKSat/Value` | Proves a bijection between good network states and assignments on the whole declared domain when all and only the indices below n occur. |
| `CountKSat/Walk` | The depth-first sum takes at most (t+2) steps per leaf in the stepped representation and bounds accumulator size using the total below 2^B. |
| `ThmCount/Defs` | Declares the route from D(b) at k=3 to Theorem C, its padding and rate contracts, and identifies three unformalized steps of the separate printed sketch. |
| `ThmCount/FrontEnd` | Adds four forced-true variables, proves the resulting assignment bijection, truncates four high output bits and certifies the wrapper and input length. |
| `ThmCount/MEps` | For rational 0<epsilon<=1/2 obtains alpha <= 73 log2(1/epsilon)/epsilon and an explicit output clause bound using 2 times 682114. |
| `ThmCount/Main` | Combines padded decoding, word trimming, finite alphabets and the time comparison. Theorem C and the closing rate follow from the supplied D(b) machine. |
| `ThmCount/Rates` | Absorbs constants, polynomial overhead and the finite n offset in the exponent using base-two logarithms, including n>=2 and the remark for n>=4. |
| `ThmCount/Remark` | Instantiates the closing time claim with RecursionWithPieces.Forms.thmVariablesB at width three. Gives a different proof route from the text. |
