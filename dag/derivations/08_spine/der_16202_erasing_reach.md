# DER-16202: Quadratic reach certificates for deletion of a zero

- **Statement** For the fixed zero-deletion rule in arbitrary word contexts, every reachable pair has a checked certificate of bit length at most (encoded instance length+2)^2. The Rust census checks words of length 0 through 4 with letters in {0,1}: every target reached by deleting zeros has a checked certificate of at most that bit length, and the deletion count plus the target length equals the source length; that census does not decide the claim for every word or every alphabet.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-10900 is the historical obligation discharged on its stated terms by the Lean module. This note records the finite census. It does not replace `pairs_append`, `trace_budget`, `short_certificate`, or `reachable_has_short_witness`.
- **Counterexamples / Excluded Scope** countermodel: a word of length 5 or greater. obstructs: reading the census as every word. countermodel: a letter other than 0 or 1. obstructs: reading the census as every alphabet. countermodel: a move that deletes a one, and any rule list other than the single zero-deletion rule. obstructs: a certificate for a pair the rule does not reach, and a bound for a different rule list. countermodel: concatenation of two arbitrary traces. obstructs: reading these rows as a check of `pairs_append` on every pair of move lists.
- **Lean / Rust / Receipt Pointers** [Lean](../../../lean4/Computation/ErasingReach.lean) · [Rust census](../../../code/rust/src/spine/succession/erasing_reach.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/ErasingReach.json)

## Census

The rule list has one rule. Its left side is the word of one zero and its right side is empty. A move is a pair \((0, k)\): rule number zero at offset \(k\). Each successful step removes one letter. On a reachable pair the number of steps in the certificate therefore satisfies

\[
|c| + |t| = |s|.
\]

The comparison class is the words of length \(0\) through \(4\) with letters in \(\{0,1\}\):

\[
\sum_{n=0}^{4} 2^n = 31.
\]

A mask chooses which zeros to delete. A word with \(z\) zeros has \(2^z\) masks, and

\[
\sum_{n=0}^{4} 3^n = 121.
\]

Two masks can meet the same target when they remove the same number of zeros from each gap. Write the source as \(0^{a_0} 1 0^{a_1} 1 \cdots 1 0^{a_m}\). The distinct targets are

\[
\prod_{i=0}^{m} (a_i + 1).
\]

The sum of that product over the 31 words is 88. The census builds one certificate per target by deleting the chosen zeros from the left. The offset of each later zero is its original index minus how many zeros were already deleted to its left. `check` runs that list on the existing reach checker. The same 88 targets are the words found by the existing bounded search at depth \(|s|\).

The bit length is not a new encoding. `enc_instance` is the rules, the source, and the target. `enc_input` appends `encCert`. The witness is that suffix. Its length is at most

\[
\bigl(|\mathrm{encInstance}| + 2\bigr)^2
\]

on each of the 88 pairs. The suffix begins with the unary length of the move count, which occupies \(|c| + 1\) bits in this encoder, and the rest is the pair encoding. That remainder is at most \(|c| \cdot (|s| + 2)\) on the same pairs. The counted verifier accepts each full encoding, and the cubic short-witness predicate of DER-12902 accepts each suffix. Neither of those extra rows leaves the 31 words.

Length 5 is not generated. A letter 2 is not generated. On the word \((1)\) and on the word \((2)\), rule zero at offset zero does not apply. The empty word is a row: the empty certificate is accepted, and one bit is the certificate length, inside the square of its instance length plus two.

The receipt `ErasingReach.json` records Lean 4.33.0 and allows `propext` and `Quot.sound`. It lists `propext` on `pairs_append`, and `propext` together with `Quot.sound` on `trace_budget`, `short_certificate`, and `reachable_has_short_witness`. This note does not add a theorem. The bound on every word and every alphabet remains the Lean proof. Whether P and NP agree stays open.
