# DER-16226: Rust census of the eight-constructor Kleene deciders on a finite bound

The Lean module `Computation.KleeneDeciders` is unchanged. It imports `Computation.DiagonalHalting`. This census does not redo `realises`, `negation`, or `precompose`, and it does not decide self-halting. Those four stay in Lean. The receipt allows only `propext` and `Quot.sound`. No agreement with `Nat.Partrec` is claimed. Codes, pair values, and bounds are integers. No floating value is formed.

The Rust census is `code/rust/math/information_theory/succession/kleene_deciders.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: for \(a\) and \(b\) from 0 through 8, check the shell \(\max(a,b)^2 \le \mathrm{pair}(a,b) < (\max(a,b)+1)^2\) and that the 81 pair values are pairwise distinct. Check that the 56 codes have pairwise distinct encodings. A code of depth 2 is not a row of that class. For \(x\) from 0 through 8, check that zero returns 0 and succ returns \(x+1\), and that no other value at most 8 is returned. Check left and right on \(\mathrm{pair}(a,b)\), pair of zero and succ, and comp of succ after succ. Check flip at 0 and at 1, comp of flip after zero, and comp of flip after comp of succ after zero on \(x\) from 0 through 4. Check right of \(\mathrm{pair}(0,n)\) for \(n\) from 0 through 8. Check that search of right at \(\mathrm{pair}(0,0)\) returns 0, and that input 1 has no output \(k \le 8\). Comparison class: the 81 pairs, the 56 codes, and those evaluation rows. Cost: 355 checked rows. The bound 8 is not a bound on every returned integer.

\[
\mathrm{pair}(a,b)=\begin{cases} b^{2}+a & \text{if }a<b,\\ a^{2}+a+b & \text{otherwise.} \end{cases}
\]

`bit(true)` is 0 and `bit(false)` is 1. `flip` is `prec succ zero`. The two bit values are rows of that encoding. They are not a decider.

The dossier is `dag/derivations/08_spine/der_16226_kleene_deciders.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/KleeneDeciders.json`.

## Census

The comparison class has three parts. The pair rows are the coordinates in \(\{0,\ldots,8\}\):

\[
9^{2}=81.
\]

On each row, \(m=\max(a,b)\) and \(m^{2} \le \mathrm{pair}(a,b) < (m+1)^{2}\). The 81 values are pairwise distinct. A coordinate of 9 is not a row.

The code rows are the four atoms and the compounds of atoms:

\[
4 + 3\cdot 4^{2} + 4 = 4+48+4=56.
\]

Encoding sends zero, succ, left, and right to 0, 1, 2, and 3, and sends the compounds to \(4\cdot\mathrm{pair}+4\), \(4\cdot\mathrm{pair}+6\), \(4\cdot\mathrm{pair}+5\), and \(4\cdot\mathrm{encode}+7\). Those 56 numbers are pairwise distinct. Depth is 0 on an atom and one more than the deeper child on a compound. A code of depth 2, including \(\mathrm{pair}(\mathrm{pair}(\mathrm{zero},\mathrm{zero}),\mathrm{zero})\), is not one of the 56. The same exclusion covers comp of flip after zero: flip itself is a code row, and that composition is an evaluation row outside the class.

For each \(x\) from 0 through 8, zero returns 0 and the other eight candidates at most 8 are not returned. Succ returns \(x+1\). When that value is at most 8 it is the only such candidate; when \(x=8\) the return is 9, and no candidate at most 8 is returned. Left on \(\mathrm{pair}(a,b)\) returns \(a\), and right returns \(b\). The nine rows with \(a=0\) are that slice of the 81, not a second carrier. Pair of zero and succ returns \(\mathrm{pair}(0,x+1)\). Comp of succ after succ returns \(x+2\).

Flip at 0 returns 1 and not 0. Flip at 1 returns 0 and not 1. Comp of flip after zero returns 1 on each \(x\) from 0 through 8. Comp of flip after comp of succ after zero returns 0 on each \(x\) from 0 through 4. Both compositions have depth 2, so neither is a code-class row.

Search of right at \(\mathrm{pair}(0,0)=0\) returns the index 0. At input \(1=\mathrm{pair}(0,1)\) every candidate \(k\) from 0 through 8 fails. That is one diverging row inside the bound. A candidate 9 is not a row of that negative search. `gate_no`, for every natural output, stays in Lean. `realises`, `negation`, and `precompose` quantify over every decider and stay in Lean. `self_halting_not_computable` stays in Lean. This census does not build that diagonal.

The cost is the checked-row count

\[
81+56+9+9+81+81+9+9+2+9+5+1+1+2=355.
\]

The nine right-of-\(\mathrm{pair}(0,n)\) checks sit inside the 81 right rows and are not added again. Depth 2 and self-halting add nothing. The receipt `KleeneDeciders.json` records the Lean check. It allows `propext` and `Quot.sound`. This note does not add a theorem.
