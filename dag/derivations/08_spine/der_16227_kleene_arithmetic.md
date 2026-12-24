# DER-16227: Arithmetic and bounded loops compile to Kleene programs

- **Statement** Composition, primitive recursion, pairing and projections realize total numeric programs, including addition, multiplication, zero branching, parity, and halving. The Rust census checks that for a and b from 0 through 8, unpair of pair a b equals (a, b) and pair of next a b equals pair a b plus 1, that for n from 0 through 80, pair of unpair n equals n and the left and right of that unpair recombine to n, that for a and k from 0 through 12 the addition recursion equals a+k, that for a and k from 0 through 8 the multiplication recursion equals a*k, that for a and b from 0 through 4 and test in {0, 1, 2} the branch recursion equals a when test is 0 and b otherwise, that for n from 0 through 32 iterating halfStep from 0 for n steps unpairs to (n/2, n%2), and that a constant built by k successors of zero equals k for k from 0 through 8 on one input, while an argument above these bounds is not a row and the census does not build the Kleene codes or claim Recursive at every input.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** The Lean module shows that addition, multiplication, zero branching, halving, and parity are `Recursive`: some code agrees at every input. This note records the finite numeric census. It does not build those codes. It does not replace `Recursive` at every input. It does not redo the DER-16226 decider census. It does not decide self-halting. DER-16223 stays in Lean.
- **Counterexamples / Excluded Scope** countermodel: a coordinate of 9, including the pair (9, 0). It is not a pair row. obstructs: reading `unpair_pair` or `next_pair` as every natural pair. countermodel: the code 81. It is not an unpair row. obstructs: reading `pair_unpair` as every natural. countermodel: an addition argument of 13, including (13, 0). It is not an addition row. obstructs: reading the addition recursion as every input. countermodel: a multiplication argument of 9. It is not a multiplication row. obstructs: reading the multiplication recursion as every input. countermodel: a branch value of 5, or a test of 3. It is not a branch row. obstructs: reading the branch recursion as every test. countermodel: the iteration count 33. It is not a half-step row. obstructs: reading halving and parity as every natural. countermodel: the successor count 9, and the input 1. Neither is a constant row. obstructs: reading `constR` as every count or every input. countermodel: a Kleene code. This census does not build one. obstructs: reading the numeric rows as the constructors in `zeroR`, `succR`, `compose`, `precR`, or `loop`. countermodel: `Recursive` at every input. It stays in Lean. obstructs: reading the box as a code that agrees at every input. countermodel: self-halting, and the DER-16226 decider rows. They are not recounted. obstructs: reading this census as a decision of self-halting. countermodel: DER-16223. It stays in Lean. obstructs: reading this census as clean-tape sequencing.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/Computation/KleeneArithmetic.lean) · [Rust census](../../../code/rust/math/information_theory/succession/kleene_arithmetic.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/KleeneArithmetic.json) · [computation note](obligation_derivations/computation.md)

## Source, assumptions, result, checks, unresolved

The source is `../../../fm/lean/Math/Computation/KleeneArithmetic.lean`. The module imports `Computation.KleeneDeciders` and this census does not redo it. The receipt allows only `propext` and `Quot.sound`. The census assumes the square-shell pairing and exact integer arithmetic. The intended result is the finite census in the statement, not a code for every input. The check is the Rust test target above. Unresolved here, and left in Lean: `Recursive` at every input, the Kleene codes named by the closure theorems, self-halting, and DER-16223. The checked-row count is the cost on this comparison class. It is not a minimum over a larger class.

## Census

`pair` is the square shell. `unpair` starts at `(0,0)` and iterates `next`. The addition tick adds 1 to the inner second coordinate. The multiplication tick adds the outer first coordinate. The branch tick returns the left value at zero steps and the right value after a positive step count. `halfStep` emits the pair of the component sum with the bit that is 1 exactly when the second component was 0.

The comparison class is the 81 coordinate rows, the 81 code rows, the 169 addition rows, the 81 multiplication rows, the 75 branch rows, the 33 half-step rows, and the 9 constant rows on the one input 0. The cost is 610 checked rows.

\[
\mathrm{pair}(a,b)=\begin{cases} b^{2}+a & \text{if }a<b,\\ a^{2}+a+b & \text{otherwise.} \end{cases}
\qquad
9^{2}=81.
\qquad
13^{2}=169.
\qquad
5^{2}\cdot 3=75.
\]

\[
81+81+81+169+81+75+33+9=610.
\]

The shell inverse agrees with iterated `next` on the 81 codes and is what the ticks call past that box. Recombination of left and right is the same 81 code rows, not a second carrier. The receipt `KleeneArithmetic.json` records the Lean check. It allows `propext` and `Quot.sound`. This note does not add a theorem.

## Atlas summary

Source: [der_16227_kleene_arithmetic.md](atlas_summaries/der_16227_kleene_arithmetic.md).

The Lean module `Computation.KleeneArithmetic` is unchanged. It imports `Computation.KleeneDeciders`. This census does not redo the decider census, does not build Kleene codes, and does not decide self-halting. `Recursive` at every input stays in Lean. DER-16223 stays in Lean. The receipt allows only `propext` and `Quot.sound`. Pair codes, counters, and bounds are integers. No floating value is formed.

The Rust census is `code/rust/math/information_theory/succession/kleene_arithmetic.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: for \(a\) and \(b\) from 0 through 8, check \(\mathrm{unpair}(\mathrm{pair}(a,b))=(a,b)\) and \(\mathrm{pair}(\mathrm{next}(a,b))=\mathrm{pair}(a,b)+1\). For \(n\) from 0 through 80, check \(\mathrm{pair}(\mathrm{unpair}(n))=n\); the left and right of that unpair recombine to \(n\), which is the same 81 rows. For \(a\) and \(k\) from 0 through 12, check the addition recursion equals \(a+k\). For \(a\) and \(k\) from 0 through 8, check the multiplication recursion equals \(a\cdot k\). For \(a\) and \(b\) from 0 through 4 and \(\mathrm{test}\in\{0,1,2\}\), check the branch recursion equals \(a\) when the test is 0 and \(b\) otherwise. For \(n\) from 0 through 32, check that iterating \(\mathrm{halfStep}\) from 0 for \(n\) steps unpairs to \((n/2,\, n\bmod 2)\). A constant built by \(k\) successors of zero equals \(k\) for \(k\) from 0 through 8, on the one input 0. Comparison class: those boxes. Cost: 610 checked rows. An argument above a box is not a row.

\[
\mathrm{pair}(a,b)=\begin{cases} b^{2}+a & \text{if }a<b,\\ a^{2}+a+b & \text{otherwise.} \end{cases}
\]

\(\mathrm{unpair}(0)=(0,0)\) and \(\mathrm{unpair}(n+1)=\mathrm{next}(\mathrm{unpair}(n))\). On the shell, \(\mathrm{next}\) moves so that the pair code increases by 1. The census iterates that definition for every checked unpair at most 80 and for each half-step result. The ticks call the square-shell inverse. That inverse agrees with the iteration on the 81 codes. It is not a second pairing.

The dossier is `dag/derivations/08_spine/der_16227_kleene_arithmetic.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/KleeneArithmetic.json`.

### Census

The comparison class is seven boxes. The pair box is the coordinates in \(\{0,\ldots,8\}\):

\[
9^{2}=81.
\]

On each row, unpair of the pair returns the coordinates, and pair of next returns the pair code plus 1. A coordinate of 9 is not a row.

The code box is \(n\) from 0 through 80, another 81 rows. Pair of unpair returns \(n\). The left and right components are that same pair, so recombination is not a second carrier. The code 81 is not a row. The shell inverse agrees on these 81 codes and is the unpair the arithmetic ticks call past this box.

Addition is \(\mathrm{recur}\) of the identity and the tick that adds 1 to the inner second coordinate. For \(a\) and \(k\) in \(\{0,\ldots,12\}\),

\[
13^{2}=169,
\]

the value is \(a+k\). An argument of 13 is not a row.

Multiplication is \(\mathrm{recur}\) of zero and the tick that adds the outer first coordinate to that inner value. For \(a\) and \(k\) in \(\{0,\ldots,8\}\), the value is \(a\cdot k\). An argument of 9 is not a row.

The branch recursion starts at \(\mathrm{pair}(a,b)\) and reads the second coordinate of the first component. Zero steps return \(a\). A positive step count returns \(b\). The rows are \(a,b\in\{0,\ldots,4\}\) and \(\mathrm{test}\in\{0,1,2\}\):

\[
5^{2}\cdot 3=75.
\]

A value of 5, or a test of 3, is not a row.

Iterating \(\mathrm{halfStep}\) from 0 for \(n\) steps, \(n\) from 0 through 32, unpairs to \((n/2,\, n\bmod 2)\). That is 33 rows. The step reads the previous pair and emits the pair of the component sum with the bit that is 1 exactly when the second component was 0. The iteration count 33 is not a row. The result for \(n=32\) is \(\mathrm{pair}(16,0)=272\), which is a half-step result and not an extra unpair row.

A constant built by \(k\) successors of zero equals \(k\) for \(k\) from 0 through 8, checked at the one input 0. That is 9 rows. The successor count 9 is not a row. A second input is not a row.

The cost is the checked-row count

\[
81+81+81+169+81+75+33+9=610.
\]

No Kleene code is built. `Recursive` at every input stays in Lean. Self-halting stays in Lean. DER-16223 stays in Lean. The DER-16226 decider rows are not recounted. The receipt `KleeneArithmetic.json` records the Lean check. It allows `propext` and `Quot.sound`. This note does not add a theorem.
