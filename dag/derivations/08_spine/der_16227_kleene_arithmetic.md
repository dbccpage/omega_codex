# DER-16227: Arithmetic and bounded loops compile to Kleene programs

- **Statement** Composition, primitive recursion, pairing and projections realize total numeric programs, including addition, multiplication, zero branching, parity, and halving. The Rust census checks that for a and b from 0 through 8, unpair of pair a b equals (a, b) and pair of next a b equals pair a b plus 1, that for n from 0 through 80, pair of unpair n equals n and the left and right of that unpair recombine to n, that for a and k from 0 through 12 the addition recursion equals a+k, that for a and k from 0 through 8 the multiplication recursion equals a*k, that for a and b from 0 through 4 and test in {0, 1, 2} the branch recursion equals a when test is 0 and b otherwise, that for n from 0 through 32 iterating halfStep from 0 for n steps unpairs to (n/2, n%2), and that a constant built by k successors of zero equals k for k from 0 through 8 on one input, while an argument above these bounds is not a row and the census does not build the Kleene codes or claim Recursive at every input.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** The Lean module shows that addition, multiplication, zero branching, halving, and parity are `Recursive`: some code agrees at every input. This note records the finite numeric census. It does not build those codes. It does not replace `Recursive` at every input. It does not redo the DER-16226 decider census. It does not decide self-halting. DER-16223 stays in Lean.
- **Counterexamples / Excluded Scope** countermodel: a coordinate of 9, including the pair (9, 0). It is not a pair row. obstructs: reading `unpair_pair` or `next_pair` as every natural pair. countermodel: the code 81. It is not an unpair row. obstructs: reading `pair_unpair` as every natural. countermodel: an addition argument of 13, including (13, 0). It is not an addition row. obstructs: reading the addition recursion as every input. countermodel: a multiplication argument of 9. It is not a multiplication row. obstructs: reading the multiplication recursion as every input. countermodel: a branch value of 5, or a test of 3. It is not a branch row. obstructs: reading the branch recursion as every test. countermodel: the iteration count 33. It is not a half-step row. obstructs: reading halving and parity as every natural. countermodel: the successor count 9, and the input 1. Neither is a constant row. obstructs: reading `constR` as every count or every input. countermodel: a Kleene code. This census does not build one. obstructs: reading the numeric rows as the constructors in `zeroR`, `succR`, `compose`, `precR`, or `loop`. countermodel: `Recursive` at every input. It stays in Lean. obstructs: reading the box as a code that agrees at every input. countermodel: self-halting, and the DER-16226 decider rows. They are not recounted. obstructs: reading this census as a decision of self-halting. countermodel: DER-16223. It stays in Lean. obstructs: reading this census as clean-tape sequencing.
- **Lean / Rust / Receipt Pointers** [Lean](../../../lean4/Computation/KleeneArithmetic.lean) · [Rust census](../../../code/rust/src/spine/succession/kleene_arithmetic.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/KleeneArithmetic.json) · [computation note](obligation_derivations/computation.md)

## Source, assumptions, result, checks, unresolved

The source is `lean4/Computation/KleeneArithmetic.lean`. The module imports `Computation.KleeneDeciders` and this census does not redo it. The receipt allows only `propext` and `Quot.sound`. The census assumes the square-shell pairing and exact integer arithmetic. The intended result is the finite census in the statement, not a code for every input. The check is the Rust test target above. Unresolved here, and left in Lean: `Recursive` at every input, the Kleene codes named by the closure theorems, self-halting, and DER-16223. The checked-row count is the cost on this comparison class. It is not a minimum over a larger class.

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
