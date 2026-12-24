# DER-16226: Boolean deciders for the eight-constructor Kleene language

- **Statement** A finite evaluation derivation defines the ordinary partial-recursive instruction semantics. The true inputs of every total Boolean decider form the halting domain of a program, negation and computable precomposition preserve the class, and no member decides self-halting. The Rust census checks that for a and b from 0 through 8 the shell max*max <= pair < (max+1)*(max+1) holds and the 81 pair values are pairwise distinct, that the 56 codes formed by the 4 atoms, by pair and comp and prec of two atoms, and by search of one atom have pairwise distinct encode values, that a code of depth 2 is not a row, that for x from 0 through 8 zero returns 0 and succ returns x+1 with no other value at most 8 returned, that left returns a and right returns b on pair a b, that pair of zero and succ returns pair 0 (x+1) and comp of succ after succ returns x+2, that flip at 0 returns 1 and at 1 returns 0 and not the other value, that comp of flip after zero returns 1 on x from 0 through 8, that comp of flip after comp of succ after zero returns 0 on x from 0 through 4, that right of pair 0 n returns n for n from 0 through 8, and that search of right at pair 0 0 returns 0 while input 1 has no output k <= 8, which is one diverging row inside the bound and does not decide self-halting.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** The Lean module is the eight-constructor Kleene language on its stated carrier. This note records the finite census. It does not replace `realises`, `negation`, or `precompose`. It does not replace `self_halting_not_computable`. It does not claim agreement with `Nat.Partrec`.
- **Counterexamples / Excluded Scope** countermodel: a code of depth 2, including pair(pair(zero, zero), zero). It is not a row of the 56. obstructs: reading the encode check as every program. countermodel: a coordinate of 9, including the pair (9, 0). It is not a pair row. obstructs: reading the shell check as every natural pair. countermodel: the output candidate 9 at input 1 of search of right. It is not a row of the bound. obstructs: reading the missing outputs k <= 8 as `gate_no` for every natural. countermodel: comp of flip after zero. It is an evaluation row and not one of the 56. obstructs: reading that composition as a code-class row. countermodel: `realises`, `negation`, and `precompose`. They quantify over every decider and stay in Lean. obstructs: reading the 56 codes as that class. countermodel: `self_halting_not_computable`. It stays in Lean. obstructs: reading this census as a decision of self-halting. countermodel: `Nat.Partrec`. It is not a row. obstructs: reading the census as agreement with that host.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/Computation/KleeneDeciders.lean) · [Rust census](../../../code/rust/math/information_theory/succession/kleene_deciders.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/KleeneDeciders.json) · [computation note](obligation_derivations/computation.md)

## Source, assumptions, result, checks, unresolved

The source is `../../../fm/lean/Math/Computation/KleeneDeciders.lean`. The module imports `Computation.DiagonalHalting` and this census does not redo it. The receipt allows only `propext` and `Quot.sound`. The census assumes the eight constructors and exact integer arithmetic. The intended result is the finite census in the statement, not a decider of self-halting and not an enumeration of every program. The check is the Rust test target above. Unresolved here, and left in Lean: every decider, the diagonal argument, `gate_no` for every output, and every code of depth greater than 1 except the two named flip compositions, which are evaluation rows and not code-class rows. The checked-row count is the cost on this comparison class. It is not a minimum over a larger class.

## Census

The comparison class is the 81 pairs, the 56 codes, and the named evaluation rows. The cost is 355 checked rows.

\[
\mathrm{pair}(a,b)=\begin{cases} b^{2}+a & \text{if }a<b,\\ a^{2}+a+b & \text{otherwise.} \end{cases}
\qquad
9^{2}=81.
\qquad
4+3\cdot 4^{2}+4=56.
\]

For \(m=\max(a,b)\) the shell is \(m^{2} \le \mathrm{pair}(a,b) < (m+1)^{2}\). The 81 values are pairwise distinct. Encoding is \(0,1,2,3\) on the atoms and \(4\cdot\mathrm{pair}+4\), \(4\cdot\mathrm{pair}+6\), \(4\cdot\mathrm{pair}+5\), \(4\cdot\mathrm{encode}+7\) on pair, comp, prec, and search. The 56 encodings are pairwise distinct.

Zero returns 0. Succ returns \(x+1\), which is 9 when \(x=8\), and no other value at most 8 is returned. Left and right split \(\mathrm{pair}(a,b)\). Pair of zero and succ returns \(\mathrm{pair}(0,x+1)\). Comp of succ after succ returns \(x+2\). `bit(true)=0` and `bit(false)=1`. Flip, which is `prec succ zero`, sends 0 to 1 and 1 to 0 and not the other value. Comp of flip after zero returns 1 on \(x\) from 0 through 8. Comp of flip after comp of succ after zero returns 0 on \(x\) from 0 through 4.

Search of right at \(\mathrm{pair}(0,0)\) returns 0. Input 1 has no output \(k \le 8\). That is one diverging row inside the bound. The row count is

\[
81+56+9+9+81+81+9+9+2+9+5+1+1+2=355.
\]

The receipt `KleeneDeciders.json` records the Lean check. It allows `propext` and `Quot.sound`. This note does not add a theorem.

## Atlas summary

Source: [der_16226_kleene_deciders.md](atlas_summaries/der_16226_kleene_deciders.md).

The Lean module `Computation.KleeneDeciders` is unchanged. It imports `Computation.DiagonalHalting`. This census does not redo `realises`, `negation`, or `precompose`, and it does not decide self-halting. Those four stay in Lean. The receipt allows only `propext` and `Quot.sound`. No agreement with `Nat.Partrec` is claimed. Codes, pair values, and bounds are integers. No floating value is formed.

The Rust census is `code/rust/math/information_theory/succession/kleene_deciders.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: for \(a\) and \(b\) from 0 through 8, check the shell \(\max(a,b)^2 \le \mathrm{pair}(a,b) < (\max(a,b)+1)^2\) and that the 81 pair values are pairwise distinct. Check that the 56 codes have pairwise distinct encodings. A code of depth 2 is not a row of that class. For \(x\) from 0 through 8, check that zero returns 0 and succ returns \(x+1\), and that no other value at most 8 is returned. Check left and right on \(\mathrm{pair}(a,b)\), pair of zero and succ, and comp of succ after succ. Check flip at 0 and at 1, comp of flip after zero, and comp of flip after comp of succ after zero on \(x\) from 0 through 4. Check right of \(\mathrm{pair}(0,n)\) for \(n\) from 0 through 8. Check that search of right at \(\mathrm{pair}(0,0)\) returns 0, and that input 1 has no output \(k \le 8\). Comparison class: the 81 pairs, the 56 codes, and those evaluation rows. Cost: 355 checked rows. The bound 8 is not a bound on every returned integer.

\[
\mathrm{pair}(a,b)=\begin{cases} b^{2}+a & \text{if }a<b,\\ a^{2}+a+b & \text{otherwise.} \end{cases}
\]

`bit(true)` is 0 and `bit(false)` is 1. `flip` is `prec succ zero`. The two bit values are rows of that encoding. They are not a decider.

The dossier is `dag/derivations/08_spine/der_16226_kleene_deciders.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/KleeneDeciders.json`.

### Census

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
