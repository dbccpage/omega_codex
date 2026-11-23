# DER-16222: A bounded binary tape projection program

- **Statement** An eight-state deterministic TM0 projects the first component of the binary pair. Its run is total on arbitrary input words with a bound of three times the input length plus one. The readout skips blank cells. The Rust census checks `fst_all` on every word of length 0 through 6 (127 words): the clock of budget \(3|w|+1\) returns, the cost is at most that budget, the machine is halted, and the output equals the first component of `dec`; checks that budget 0 returns none on each of those words, because state 0 moves; checks `fst_pair` on every pair of words of length 0 through 3 (225 pairs): the output equals the first word and `dec` of `tpair` equals that pair; and checks one tape whose cells are some true, blank, and some false, whose output is true then false, while a word of length 7 is not a row, a component of length 4 is not a row, and every longer word, `eraseRun`, `scanRun`, and DER-16223 stay in Lean.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** The Lean module is the projection on every word. This note records the finite census. It does not replace `run_clock`, `eraseRun`, `scanRun`, `fst_all`, or `fst_pair`. It does not close DER-16223.
- **Counterexamples / Excluded Scope** countermodel: a word of length 7. It is not a row. obstructs: reading the census as `fst_all` for every word. countermodel: a pair component of length 4. It is not a row. obstructs: reading the census as `fst_pair` for every pair. countermodel: budget 0 on a census word. The clock returns none, because state 0 moves. obstructs: reading a zero budget as the halted projection. countermodel: one tape whose cells are some true, blank, and some false. The output is true then false. obstructs: reading `output` as every cell. countermodel: `eraseRun` and `scanRun`. They are not census rows. obstructs: reading the census as those two proofs. countermodel: DER-16223. It stays open. obstructs: reading this census as the sequencing cost model.
- **Lean / Rust / Receipt Pointers** [Lean](../../../lean4/Computation/TMProjection.lean) · [Rust census](../../../code/rust/src/spine/succession/tm_projection.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/TMProjection.json) · [computation note](obligation_derivations/computation.md)

## Source, assumptions, result, checks, unresolved

The source is `lean4/Computation/TMProjection.lean`. The receipt allows only `propext` and `Quot.sound`. The census assumes the transition table, `TuringRewriting.step`, and exact integer arithmetic. The intended result is the finite census in the statement, not a second proof for every word. The check is the Rust test target above. Unresolved here, and left in Lean: every longer word, `eraseRun`, and `scanRun`. DER-16223 stays open. The step bound is the budget on these rows. It is not a minimum over machines.

## Census

The comparison class is the words of length 0 through 6, the pairs of words of length 0 through 3, and one tape. The cost is the transition count \(k\), required to satisfy \(k\le 3|w|+1\).

\[
|\{w : |w|\le 6\}|=2^7-1=127,
\]

\[
|\{(x,y) : |x|\le 3,\ |y|\le 3\}|=15^2=225.
\]

State 0 moves right on every cell, so each of the 127 initial configurations has a step. Budget 0 therefore returns none on all 127 rows.

\[
\mathrm{dec}(a{::}b{::}w)=\begin{cases}(a{::}\mathrm{dec}(w)_1,\ \mathrm{dec}(w)_2)& a=b,\\ ([],\ w)& a\neq b,\end{cases}
\]

and a word shorter than 2 decodes to two empty lists. Doubling and the separator are

\[
\mathrm{tpair}(x,y)=\mathrm{dbl}(x)\mathbin{+\mkern-6mu+}[\mathsf{true},\mathsf{false}]\mathbin{+\mkern-6mu+}y.
\]

On each of the 225 pairs, `dec` of `tpair` returns the pair, and the clocked output is the first word. The tape whose order is some true, blank, some false has output true then false: the blank is dropped. Length 7 is not among the 127 words. Length 4 is not among the 15 components.

The receipt `TMProjection.json` records Lean 4.33.0. It allows `propext` and `Quot.sound`. This note does not add a theorem.
