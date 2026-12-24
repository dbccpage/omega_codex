# DER-16227: Rust census of Kleene arithmetic on a finite box

The Lean module `Computation.KleeneArithmetic` is unchanged. It imports `Computation.KleeneDeciders`. This census does not redo the decider census, does not build Kleene codes, and does not decide self-halting. `Recursive` at every input stays in Lean. DER-16223 stays in Lean. The receipt allows only `propext` and `Quot.sound`. Pair codes, counters, and bounds are integers. No floating value is formed.

The Rust census is `code/rust/math/information_theory/succession/kleene_arithmetic.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: for \(a\) and \(b\) from 0 through 8, check \(\mathrm{unpair}(\mathrm{pair}(a,b))=(a,b)\) and \(\mathrm{pair}(\mathrm{next}(a,b))=\mathrm{pair}(a,b)+1\). For \(n\) from 0 through 80, check \(\mathrm{pair}(\mathrm{unpair}(n))=n\); the left and right of that unpair recombine to \(n\), which is the same 81 rows. For \(a\) and \(k\) from 0 through 12, check the addition recursion equals \(a+k\). For \(a\) and \(k\) from 0 through 8, check the multiplication recursion equals \(a\cdot k\). For \(a\) and \(b\) from 0 through 4 and \(\mathrm{test}\in\{0,1,2\}\), check the branch recursion equals \(a\) when the test is 0 and \(b\) otherwise. For \(n\) from 0 through 32, check that iterating \(\mathrm{halfStep}\) from 0 for \(n\) steps unpairs to \((n/2,\, n\bmod 2)\). A constant built by \(k\) successors of zero equals \(k\) for \(k\) from 0 through 8, on the one input 0. Comparison class: those boxes. Cost: 610 checked rows. An argument above a box is not a row.

\[
\mathrm{pair}(a,b)=\begin{cases} b^{2}+a & \text{if }a<b,\\ a^{2}+a+b & \text{otherwise.} \end{cases}
\]

\(\mathrm{unpair}(0)=(0,0)\) and \(\mathrm{unpair}(n+1)=\mathrm{next}(\mathrm{unpair}(n))\). On the shell, \(\mathrm{next}\) moves so that the pair code increases by 1. The census iterates that definition for every checked unpair at most 80 and for each half-step result. The ticks call the square-shell inverse. That inverse agrees with the iteration on the 81 codes. It is not a second pairing.

The dossier is `dag/derivations/08_spine/der_16227_kleene_arithmetic.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/KleeneArithmetic.json`.

## Census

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
