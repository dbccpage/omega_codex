# DER-16224: Polynomial classes and uniform clean-output tape machines

- **Statement** For each language of binary words, the P and NP predicates of the clean tape model agree in both directions with polynomially clocked finite tape deciders and verifiers in the same terminal convention. A deterministic clock recovers the program and the number of transitions. The Rust census checks ready output for every word of length 0 through 6 and every left and right pad from 0 through 3 (2032 rows); checks that `fstMachine` from the unpadded ready configuration and from every left and right pad in 0 through 2, on every word of length 0 through 4 (279 runs), halts within budget \(3|w|+1\) with the same output word and the same transition count as the unpadded run; and on the 127 unpadded words records whether the output equals the one-bit list true and that the observed count is at most \(3(|w|+1)\). That finite table does not place a language in P or NP. A word of length 7 is not a row. A pad of 4 is not a row. A second machine is not a row. Every language, every program, and DER-16223 stay in Lean.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** The Lean module is the correspondence for every language. This note records the finite census. It does not replace `padded_run`, `initial_pad`, `padded_io`, `p_iff`, or `np_iff`. It does not close DER-16223.
- **Counterexamples / Excluded Scope** countermodel: a word of length 7. It is not a row. obstructs: reading the census as ready output, a padded run, or the table for every word. countermodel: a pad of 4. It is not a row. obstructs: reading the census as every blank padding. countermodel: a second machine. It is not a row. obstructs: reading the census as every program. countermodel: the 127-row record of whether the output equals \([\mathsf{true}]\). It is one table. obstructs: reading the table as `p_iff` or as membership of a language in P. countermodel: a certificate search. None is performed. obstructs: reading the table as `np_iff` or as membership of a language in NP. countermodel: DER-16223, including `left_step`, `switch`, `chain_run`, and `model_composition_cost`. They are not census rows. obstructs: reading this census as the sequencing cost model.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/Computation/TMClassCorrespondence.lean) · [Rust census](../../../code/rust/math/information_theory/succession/tm_class_correspondence.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/TMClassCorrespondence.json) · [computation note](obligation_derivations/computation.md)

## Source, assumptions, result, checks, unresolved

The source is `../../../fm/lean/Math/Computation/TMClassCorrespondence.lean`. The ready configuration is imported from `Computation.TMSequencing`. The receipt allows only `propext` and `Quot.sound`. The census assumes the eight-state transition table of DER-16222, `TuringRewriting.step`, and exact integer arithmetic. The intended result is the finite census in the statement, not a decision of `p_iff` or `np_iff`. The check is the Rust test target above. Unresolved here, and left in Lean: every language, every program, words of length 7, pads of 4, and DER-16223. The step bounds are the budgets on these rows. They are not minima over machines.

## Census

The comparison class is the words of length 0 through 6 with left and right pads 0 through 3, the words of length 0 through 4 with left and right pads 0 through 2, and the unpadded table on the 127 words. The cost is the transition count \(k\).

\[
|\{w : |w|\le 6\}|=2^7-1=127,
\]

\[
127\cdot 4^2=2032,
\]

\[
|\{w : |w|\le 4\}|=2^5-1=31,
\]

\[
31\cdot 3^2=279.
\]

\[
\mathrm{ready}(q,w,l,r)=\langle q,\ \mathsf{none},\ \mathsf{replicate}(l,\mathsf{none}),\ \mathsf{map}(\mathsf{some},w)\mathbin{+\mkern-6mu+}\mathsf{replicate}(r,\mathsf{none})\rangle,
\]

and output drops blanks, so \(\mathrm{output}(\mathrm{ready}(q,w,l,r))=w\). The entry is state 0. On each of the 279 runs the clock budget is \(B(n)=3n+1\), the machine halts, and the output word and the transition count agree with the unpadded run. On each of the 127 table rows the observed count satisfies \(k\le L(n)\) for \(L(n)=3(n+1)\). The number of those rows whose output is \([\mathsf{true}]\) is 17, the words that open with two trues and whose next pair is absent or unequal. That split is the recorded table. It does not place the language in P or NP.

The receipt `TMClassCorrespondence.json` records Lean 4.33.0. It allows `propext` and `Quot.sound`. This note does not add a theorem.

## Atlas summary

Source: [der_16224_tm_class_correspondence.md](atlas_summaries/der_16224_tm_class_correspondence.md).

The Lean module `Computation.TMClassCorrespondence` is unchanged. It imports `Computation.TMSequencing` for the ready configuration. The receipt allows only `propext` and `Quot.sound`. This census uses the same eight-state `fstMachine` and the same `TuringRewriting.step` as DER-16222. It does not build a second machine. The cells are bits or blank, and the step count is an integer, not a float.

The Rust census is `code/rust/math/information_theory/succession/tm_class_correspondence.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: check `ready_output` on every word of length 0 through 6 and every left and right pad from 0 through 3. On every word of length 0 through 4, run `fstMachine` from the unpadded ready configuration and from every left and right pad in 0 through 2, at budget \(3|w|+1\). Each run halts, the transition count is at most that budget, and every padded run has the same output word and the same transition count as the unpadded run. On the 127 unpadded words of length 0 through 6, record whether the output equals the one-bit list true, and record that the observed count is at most \(3(|w|+1)\). Comparison class: those words and those pads of this one machine. A word of length 7 is not a row. A pad of 4 is not a row. A second machine is not a row. Cost: the transition count \(k\) against \(3|w|+1\) on the runs, and against \(3(|w|+1)\) on the recorded table. Neither bound is a minimum over machines. The table does not place a language in P or NP.

`ready q w l r` puts state \(q\) on a blank head, with \(l\) blanks nearest the head on the left and the word followed by \(r\) blanks on the right. Output reverses the left list, appends the head and the right list, and drops blanks, so the ready configuration reads back \(w\). The entry in this census is state 0. Two paddings of the same word differ only by those blanks. A finished run of this machine keeps its output word and its transition count when the blank padding changes, on the rows above. `p_iff` and `np_iff` quantify over every language. The census does not decide them. It does not search certificates. Every language, every program, and DER-16223 stay in Lean.

The dossier is `dag/derivations/08_spine/der_16224_tm_class_correspondence.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/TMClassCorrespondence.json`.

### Census

A cell is blank, false, or true. The enabled transitions are the eight-state table of DER-16222. Every other pair halts. State 0 moves right on every cell, including blank. The machine never moves left, and every write in the table is a blank.

\[
\mathrm{ready}(q,w,l,r)=\langle q,\ \mathsf{none},\ \mathsf{replicate}(l,\mathsf{none}),\ \mathsf{map}(\mathsf{some},w)\mathbin{+\mkern-6mu+}\mathsf{replicate}(r,\mathsf{none})\rangle.
\]

\[
\mathrm{output}(\mathrm{ready}(q,w,l,r))=w.
\]

The word class has \(1+2+4+8+16+32+64=127\) rows. Each ready row chooses a left pad and a right pad in \(\{0,1,2,3\}\), so there are \(4^2=16\) pads and \(127\cdot 16=2032\) ready rows. A word of length 7 contributes no row. A pad of 4 contributes no row.

The run class has \(1+2+4+8+16=31\) words. Each run row chooses a left pad and a right pad in \(\{0,1,2\}\), so there are \(3^2=9\) pads and \(31\cdot 9=279\) runs, including the unpadded corner \((0,0)\). The budget is the transition count against

\[
B(n)=3n+1.
\]

The recorded table is one row for each of the 127 unpadded words. Its bound is

\[
L(n)=3(n+1).
\]

\(B(n)\le L(n)\) holds because \(3n+1\le 3n+3\). Meeting \(L\) on these 127 rows is not membership in P. The accept bit on a row is whether the halted output equals \([\mathsf{true}]\). For this machine that bit agrees with the first component of `dec` being exactly that list: the word opens with two trues, and the next pair is absent or unequal. Those words number \(1+2+2+4+8=17\). The other 110 rows are recorded as not that list. No certificate is searched, and a second machine is not a row.
