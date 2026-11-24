# DER-16224: Polynomial classes and uniform clean-output tape machines

- **Statement** For each language of binary words, the P and NP predicates of the clean tape model agree in both directions with polynomially clocked finite tape deciders and verifiers in the same terminal convention. A deterministic clock recovers the program and the number of transitions. The Rust census checks ready output for every word of length 0 through 6 and every left and right pad from 0 through 3 (2032 rows); checks that `fstMachine` from the unpadded ready configuration and from every left and right pad in 0 through 2, on every word of length 0 through 4 (279 runs), halts within budget \(3|w|+1\) with the same output word and the same transition count as the unpadded run; and on the 127 unpadded words records whether the output equals the one-bit list true and that the observed count is at most \(3(|w|+1)\). That finite table does not place a language in P or NP. A word of length 7 is not a row. A pad of 4 is not a row. A second machine is not a row. Every language, every program, and DER-16223 stay in Lean.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** The Lean module is the correspondence for every language. This note records the finite census. It does not replace `padded_run`, `initial_pad`, `padded_io`, `p_iff`, or `np_iff`. It does not close DER-16223.
- **Counterexamples / Excluded Scope** countermodel: a word of length 7. It is not a row. obstructs: reading the census as ready output, a padded run, or the table for every word. countermodel: a pad of 4. It is not a row. obstructs: reading the census as every blank padding. countermodel: a second machine. It is not a row. obstructs: reading the census as every program. countermodel: the 127-row record of whether the output equals \([\mathsf{true}]\). It is one table. obstructs: reading the table as `p_iff` or as membership of a language in P. countermodel: a certificate search. None is performed. obstructs: reading the table as `np_iff` or as membership of a language in NP. countermodel: DER-16223, including `left_step`, `switch`, `chain_run`, and `model_composition_cost`. They are not census rows. obstructs: reading this census as the sequencing cost model.
- **Lean / Rust / Receipt Pointers** [Lean](../../../lean4/Computation/TMClassCorrespondence.lean) · [Rust census](../../../code/rust/src/spine/succession/tm_class_correspondence.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/TMClassCorrespondence.json) · [computation note](obligation_derivations/computation.md)

## Source, assumptions, result, checks, unresolved

The source is `lean4/Computation/TMClassCorrespondence.lean`. The ready configuration is imported from `Computation.TMSequencing`. The receipt allows only `propext` and `Quot.sound`. The census assumes the eight-state transition table of DER-16222, `TuringRewriting.step`, and exact integer arithmetic. The intended result is the finite census in the statement, not a decision of `p_iff` or `np_iff`. The check is the Rust test target above. Unresolved here, and left in Lean: every language, every program, words of length 7, pads of 4, and DER-16223. The step bounds are the budgets on these rows. They are not minima over machines.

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
