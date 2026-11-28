# How many bit strings does the 3-SAT reader identify?

AuthorityEffect None

## Statement

Anthropic’s stepped 3-SAT machine reads **189 different bit strings** as the one-variable, one-clause formula \(x_0\). It reads 64 strings as the empty formula and 63 as the formula with one empty clause. The latter two cases have opposite satisfiability answers. This gives a concrete instance of Jeremy H. Carroll’s projection question. A decoded formula suffices to ask whether the formula has a model. Recovering the submitted bit string, its length, or the position of an erased slot requires more information. [Carroll’s projection paper and its use in this DAG](projection_obstruction.md) · [Anthropic’s decoder](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Prog/Decode.lean)

## Holds On (Terms)

Fix the number \(n\) returned by the reader and a target ordered list of clauses \(F=(C_1,\ldots,C_m)\). Let \(w=\operatorname{Nat.log2}(2n)+1\), where Lean gives \(w=1\) at \(n=0\). Each complete clause occupies three slots of \(w\) bits each. The low bit comes first. Slot zero is erased. The positive slot values \(2i+1\) and \(2i+2\) name the negative and positive literals of variable \(i\). For the count below, each target literal must have a code that fits and each clause must have length \(k_i\le3\). A target violating either condition has no preimage. The decoder itself also accepts names outside the header’s declared variable range. [Fixed-width words](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Prog/Chunks.lean) · [Decoder and encoder inverse theorem](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Prog/Decode.lean)

## Discharges / Extends

Over all finite input words the number of presentations of this particular pair \((n,F)\) is

\[
\bigl(2^{3w}-1\bigr)\prod_{i=1}^m {3\choose k_i}+\mathbf{1}_{m=0}.
\]

With a terminating zero after the \(n\) initial ones, each clause has \({3\choose k_i}\) possible sets of occupied positions. The order of its literals fixes their values in those positions, including when two literals agree. Concatenation makes the choices independent. After the last complete clause the reader ignores \(s\) bits for any \(0\le s<3w\), giving \(1+2+\cdots+2^{3w-1}\) possible endings. The one remaining word consisting entirely of \(n\) ones has no delimiter and decodes to the empty formula. This also accounts for the zero-length bit string at \(n=0\). A complete all-zero block contributes an empty clause.

| Target at \(n=1\) | Layouts of complete clauses | Ignored endings per layout | No delimiter | Total |
| --- | ---: | ---: | ---: | ---: |
| One clause containing \(x_0\) | 3 | 63 | 0 | 189 |
| Empty formula | 1 | 63 | 1 | 64 |
| One empty clause | 1 | 63 | 0 | 63 |

In the actual wire format, both **10010000** and **100001001** decode as \(x_0\). The first writes the positive literal into slot one. The second writes it into slot two and appends an ignored one. The encoder chooses a single spelling with trailing zero slots, the delimiter and no fragment. The source proves that decoding its encoder recovers the declared dimension and the ordered clauses of a formula with clauses of length at most three. The stated polynomial input-size bound also uses distinct clauses. [Wire equations and source theorems](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Prog/Decode.lean)

| Computation next in the package | What the observer or counter must preserve |
| --- | --- |
| Decide SAT | The decision program uses the formula component. An empty clause immediately gives false. Otherwise it visits every sparsification leaf and folds OR over positive leaf values. This establishes which answer the machine asks for. The counted walk supplies the separate time and stack bounds. [Decision program](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Prog/Sat.lean) · [Counted traversal](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Prog/Walk.lean) |
| Count models of a network | Occurrences of a shared variable must agree. Unused variables must be false in the source model. Dropping that term can double the assignment count on adding a free unused variable. [Model and count correspondence](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Math/SatNet.lean) |
| Replace finite labels by bit names | A bijection on allowed names and a zero contribution from unused label names preserve the sum. The state encodings in the pullback theorem must cover the full bit domain. Giving two bit names to one contributing label with weight one would count it twice. [Code domain](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Math/Code.lean) · [Pullback of the network value](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Math/Pull.lean) |
| Merge network classes | Prescribed lengths and a zero suffix give each tuple one padded name. Testing the suffix uses a separately supplied width. The diagonal carries a node weight. [Program](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Prog/NetProg.lean) · [Sum preservation](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Prog/NetVal.lean) |
| Price a network evaluation | The brute-force procedure visits \(2^{\binom K2\lambda}\) edge labelings for \(K\) nodes and \(\lambda\)-bit labels. Its resource bounds charge a service for correctly shaped tensor queries. A cost bound on an ordinary tape requires an implementation and pricing of that service. [Brute evaluator](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Prog/Brute.lean) · [Query contract](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Prog/Spec.lean) |

The source reading covers every file of the frozen ETH machine directory. The receipt indexes all 43 modules under *StepMachines* by individual reading, imports, line range and source digest. Anthropic, PBC supplies the Lean development under Apache 2.0. Its sparsification development builds on work by Russell Impagliazzo, Ramamohan Paturi and Francis Zane. Carroll supplies the question about what a readout preserves. The preimage count and controls here are local work. [Source readings and receipt](sat_input_fibers.json)

## Counterexamples / Excluded Scope

The word **10110000** declares one variable and decodes to the negative literal of variable 1, outside the declared index range. The external machine statement specifies behavior on encoded instances. To use it as a validator for submitted files, one needs a separate input-language specification. The distinction matters before relating raw-string counts to assignment counts, or transferring a time bound between encodings.

One prose comment above the network program’s *isOne* puts a same-class pair in the unit-factor case when \(b\le a\). The defining test uses \(b<a\), and *isW* supplies the diagonal weight. The proof about the pair factors follows the implementation. One node with one state of weight two makes the distinction visible. Treating its diagonal as a unit would give one. [Program branch](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Prog/NetProg.lean) · [Pair-factor proof](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/StepMachines/Prog/NetVal.lean)

## Lean / Rust / Receipt Pointers

Eight public local Lean theorems characterize the three-slot layouts, prove that complete-body layouts are exhaustive and have no duplicates, count them for arbitrary clause lists, and sum the short suffix lengths. A separate Lean replay runs six equations extracted from the frozen source with its proved expression for the word width. It checks the wire examples and counts all one-variable words with zero or one complete clause. Rust independently decodes all 131,071 words through sixteen bits and checks every observed multiplicity against the length-bounded formula. The general passage from raw bits to the abstract slot theorem is the counting argument above. A uniform Lean theorem directly over the original wire decoder is still open. [Lean layouts](../../lean/ComputationReview/SatInputFibers.lean) · [Rust enumeration](../../rust/src/sat_input_fibers.rs) · [Replay](../../code/claims/sat_input_fibers.py) · [Recorded inputs, imports and checks](sat_input_fibers.json)
