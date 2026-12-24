# DER-16222: A bounded binary tape projection program

- **Statement** An eight-state deterministic TM0 projects the first component of the binary pair. Its run is total on arbitrary input words with a bound of three times the input length plus one. The readout skips blank cells. The Rust census checks `fst_all` on every word of length 0 through 6 (127 words): the clock of budget \(3|w|+1\) returns, the cost is at most that budget, the machine is halted, and the output equals the first component of `dec`; checks that budget 0 returns none on each of those words, because state 0 moves; checks `fst_pair` on every pair of words of length 0 through 3 (225 pairs): the output equals the first word and `dec` of `tpair` equals that pair; and checks one tape whose cells are some true, blank, and some false, whose output is true then false, while a word of length 7 is not a row, a component of length 4 is not a row, and every longer word, `eraseRun`, `scanRun`, and DER-16223 stay in Lean.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** The Lean module is the projection on every word. This note records the finite census. It does not replace `run_clock`, `eraseRun`, `scanRun`, `fst_all`, or `fst_pair`. It does not close DER-16223.
- **Counterexamples / Excluded Scope** countermodel: a word of length 7. It is not a row. obstructs: reading the census as `fst_all` for every word. countermodel: a pair component of length 4. It is not a row. obstructs: reading the census as `fst_pair` for every pair. countermodel: budget 0 on a census word. The clock returns none, because state 0 moves. obstructs: reading a zero budget as the halted projection. countermodel: one tape whose cells are some true, blank, and some false. The output is true then false. obstructs: reading `output` as every cell. countermodel: `eraseRun` and `scanRun`. They are not census rows. obstructs: reading the census as those two proofs. countermodel: DER-16223. It stays open. obstructs: reading this census as the sequencing cost model.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/Computation/TMProjection.lean) · [Rust census](../../../code/rust/math/information_theory/succession/tm_projection.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/TMProjection.json) · [computation note](obligation_derivations/computation.md)

## Source, assumptions, result, checks, unresolved

The source is `../../../fm/lean/Math/Computation/TMProjection.lean`. The receipt allows only `propext` and `Quot.sound`. The census assumes the transition table, `TuringRewriting.step`, and exact integer arithmetic. The intended result is the finite census in the statement, not a second proof for every word. The check is the Rust test target above. Unresolved here, and left in Lean: every longer word, `eraseRun`, and `scanRun`. DER-16223 stays open. The step bound is the budget on these rows. It is not a minimum over machines.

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

## Atlas summary

Source: [der_16222_tm_projection.md](atlas_summaries/der_16222_tm_projection.md).

The Lean module `Computation.TMProjection` is unchanged. It imports `Computation.BinaryTMClock` and `Computation.PolyTimeClasses`. The machine is `fstMachine`, a program with eight states. The step is `TuringRewriting.step`. The receipt allows only `propext` and `Quot.sound`. This census does not build a second machine. The cells are bits or blank, and the step count is an integer, not a float.

The Rust census is `code/rust/math/information_theory/succession/tm_projection.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: project the first component of `dec` by one fixed machine. On every word of length 0 through 6, `clock` of budget \(3|w|+1\) from the initial configuration returns a halted configuration whose output is the first component of `dec`, and the cost is at most that budget. On each of those words, budget 0 returns nothing, because state 0 moves. On every pair of words of length 0 through 3, the same clock on `tpair` returns the first word, and `dec` of `tpair` returns that pair. One tape whose cells are some true, blank, and some false has output true then false. Comparison class: the 127 words of length 0 through 6, the 225 pairs of words of length 0 through 3, and that one tape. A word of length 7 is not a row. A component of length 4 is not a row. Cost: the number of transitions \(k\) against \(3|w|+1\). That bound is the budget of this machine on these rows. It is not a minimum over machines.

On this class the clock returns, the machine is halted, and the readout is the first component. The blank cell on the checked tape is not an output bit. The census does not list every longer word. `eraseRun`, `scanRun`, and DER-16223 stay in Lean.

The dossier is `dag/derivations/08_spine/der_16222_tm_projection.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/TMProjection.json`.

### Census

A cell is blank, false, or true. State \(q\) is in \(\{0,1,2,3,4,5,6,7\}\). The enabled transitions are

\[
\begin{align*}
0,\ \text{any} &\mapsto (1,\ \text{move right}),\\
1,\ \mathsf{some}\ b &\mapsto (\text{if }b\text{ then }3\text{ else }2,\ \text{write blank}),\\
2,\ \text{any} &\mapsto (4,\ \text{move right}),\\
3,\ \text{any} &\mapsto (5,\ \text{move right}),\\
4,\ \mathsf{some}\ \mathsf{false} &\mapsto (1,\ \text{move right}),\\
5,\ \mathsf{some}\ \mathsf{true} &\mapsto (1,\ \text{move right}),\\
4,\ \mathsf{some}\ \mathsf{true} &\mapsto (6,\ \text{write blank}),\\
5,\ \mathsf{some}\ \mathsf{false} &\mapsto (6,\ \text{write blank}),\\
6,\ \text{any} &\mapsto (7,\ \text{move right}),\\
7,\ \mathsf{some}\ \_ &\mapsto (6,\ \text{write blank}).
\end{align*}
\]

Every other pair halts. The initial configuration puts state 0 on a blank head, with the word as the right list. Moving off a list reads blank. A write replaces the head. Output reverses the left list, appends the head and the right list, and drops blanks.

\[
\mathrm{dec}([])=\mathrm{dec}([b])=([],[]),
\]

\[
\mathrm{dec}(a{::}b{::}w)=\begin{cases}(a{::}\mathrm{dec}(w)_1,\ \mathrm{dec}(w)_2)& a=b,\\ ([],\ w)& a\neq b.\end{cases}
\]

\[
\mathrm{tpair}(x,y)=\mathrm{dbl}(x)\mathbin{+\mkern-6mu+}[\mathsf{true},\mathsf{false}]\mathbin{+\mkern-6mu+}y,
\]

with \(\mathrm{dbl}([])=[]\) and \(\mathrm{dbl}(b{::}x)=[b,b]\mathbin{+\mkern-6mu+}\mathrm{dbl}(x)\).

The word class has \(1+2+4+8+16+32+64=127\) rows. The pair class has \((1+2+4+8)^2=225\) rows. Budget 0 contributes 127 rows, each returning nothing. The blank-skip tape is one row. A word of length 7 contributes no row. A component of length 4 contributes no row.
