# What a short program tells us

AuthorityEffect None

## Statement

Fix a binary prefix machine M. Among all output words of length n, at most 2^L different words have a halting description of length at most L. For n ≥ L the bound is sharp over this class of machines. For example, read exactly three program bits and append three zeroes. This produces eight different six-bit words using programs shorter than four bits. The machine can take an arbitrary amount of time to return each output.

## Holds On (Terms)

The alphabet, finite lists of bits, word equality, length, evaluation and prefix-free domain are supplied. In the imported Lean module the evaluator has type `Word → Option Word`. A value of this type already assigns an outcome to every word. Treating it as a computable total test for halting arbitrary Turing machines would require another argument. `some x` witnesses an output, and the absence of any description of x is allowed. Prefix-freeness concerns the halting **inputs**. Multiple descriptions can give the same output.

Let P be the halting programs of length at most L. Each has at least one distinct length-L extension, since two different members of a prefix-free P cannot have a common extension. Hence |P| ≤ 2^L. Mapping each program to its output and restricting to words of length n can only reduce that count. For strict length < m the bound is zero at m = 0 and at most 2^(m−1) otherwise. The construction `p ↦ p ++ 0^(n−L)` on precisely the length-L words attains the bound when n ≥ L. A fixed self-delimiting interpreter need not attain it at every length. [Lean proof](../../lean/ComputationReview/PrefixBudget.lean) · [Independent Rust enumeration](../../rust/src/prefix_budget.rs)

## Discharges / Extends

| Node | What the review supplies | What remains |
| --- | --- | --- |
| CMP-004 · binary | Counting starts with an alphabet and decidable equality on words. | Relative naming of two witnessed poles still requires a reference. |
| CMP-010–012 · machines, universality, halting | The imported prefix evaluator lets us count distinct outputs. A computable step-indexed tape simulation lets us observe halting within a deadline. | Give the effective translator from program codes, prefix-free input framing, output decoder, simulation relation and treatment of divergence. |
| CMP-013 · cost | Kraft counts description bits. On a different term sheet the stack transfer costs 2 times the word length plus one step. Source coding prices a message using supplied positive counts. | Price the interpreter, decoder, framing and execution separately when comparing runtimes. |
| CMP-019 · irreducibility | The cap limits how many outputs can have a short description on one machine. | Give the prediction task, comparison algorithms, access model and claimed time lower bound. |
| CMP-029 · ETH | In the external finite-stack formalization, converting a unary list to its binary length has polynomial cost. Producing one output bit per unit requires a bound on output length. The eleven upstream modules in the receipt give the relevant arithmetic, list and table operations. | Supply a costed translation from the external machine and reconcile its input promise with the local decider. |

The stack and prefix examples share a question from Jeremy H. Carroll’s projection paper. Which query survives a choice of what to retain? The count of short descriptions is a valid report about both machines in the example below. Whether one chosen target ever appears can differ. Carroll’s fiber criterion asks for two inputs with the same report and different target answers. An obstacle caused by losing information and the cost of computing an answer from a sufficient report require different arguments. [Carroll’s paper](../../../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md) · [Continuation criterion](cmp-008.md) · [Cost terms](cmp-013.md)

### When a finite prefix certifies every later report

In §5.16 Jeremy H. Carroll asks which finite observations certify that a residual stays zero. For a fixed finite-dimensional linear evolution and a polynomial readout, the paper lifts the state to a space on which the readout is linear. Write z for the lifted initial state, A for the lifted generator and O for the observation. A checked relation among **state vectors**, `A^k z = Σ cᵢ A^i z` for i < k, gives the same recurrence for the reports `bⱼ = O A^j z` at every shift j. Then k initial zero reports imply that every report is zero. In the paper these reports are derivatives of the residual, so the finite-dimensional matrix exponential gives the continuous-time conclusion. The paper credits earlier work on polynomial lifting and linear observability. [Theorem 5.16 and prior art](../../../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md#516-finite-onset-or-persistent-zero-for-polynomial-defects)

A three-position shift register makes the boundary visible. Start with (1,0,0), shift right, and read only the last position. Its first three reports are **0, 0, 1**. A second machine that discards a bit before it reaches the last position gives **0, 0, 0**. A proposed degree-two certificate for the first machine fails because its twice-shifted state is (0,0,1). For the second machine the twice-shifted state is zero. Two agreeing output samples alone cannot distinguish the cases.

The local Lean lemma `zero_from_silent_windows` accepts any report type and a specified zero value. Given a width-k rule that propagates every silent window and k initial zeros, it proves silence at all discrete indices. The Rust test checks both state relations above. The lift, exact state arithmetic, rule for propagation, and dimension bound are additional terms when applying this argument to a machine. Arbitrary tape-machine execution supplies none of them merely from a finite timeout. [Lean proof](../../lean/ComputationReview/PrefixBudget.lean) · [Rust control](../../rust/src/prefix_budget.rs)

## Counterexamples / Excluded Scope

- Take two machines that return `0000` on program `0` and otherwise reject all programs of length at most two. Give the second machine one additional successful program, `11111 ↦ 1111`. All the short observations agree. The target `1111` is unreachable on the first machine and reachable on the second.
- For any chosen deadline d, a report can be empty through d and return a value at d+1. This finite counterexample addresses a fixed timeout. The halting diagonalization uses additional machine terms in CMP-012.
- A singleton code containing the empty word satisfies Kraft. Concatenating one or two copies gives the same empty message. The count must travel separately to decode the number of occurrences.
- The archived Python helper for all words of length zero returns `["0"]`. The correct answer is `[""]`. Its recorded output sweep starts at length one. The separate depth-three prefix-tree enumeration includes the empty word as the root.
- Both frozen cards DER-501 and DER-502 define `rust_checks` twice. The second entry points to an unrelated primitive-difference check. The Rust paths in their body omit `src/` after `code/rust/`. The local receipt records the checked-in G07 checker, its library entry and the source-coding implementation at the guide revision.

## Lean / Rust / Receipt Pointers

The first three local Lean declarations report `propext` and `Quot.sound`. The finite-deadline declaration has no axiom dependencies. The discrete recurrence uses `propext` and `Quot.sound`. Rust examined all 32,768 subsets of the 15 words through length three. Exactly 677 were prefix-free and 26 filled the Kraft bound. The maxima at budgets zero through three were 1, 2, 4 and 8. A second test checked the target that only the longer program reaches. The earlier Python prefix worker reproduced its archived stdout byte for byte. Its result and the separate archived 62-declaration source-coding report have distinct provenance. [Evidence, source lines and credits](program_length_evidence.json)

The receipt also identifies 14 packaged CPython caches by comparing all 418 nested and top-level code objects to fresh compilation under CPython 3.12. The comparison reads the caches without executing them. It gives byte coverage independent of the semantic review of the corresponding source files. [Cache checker](../../code/review_corpus.py) · [Upstream ETH sources, credited to Claude (Anthropic)](https://github.com/anthropics/formal-math/tree/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/ToTuring/Lib)
