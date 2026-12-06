# G30

AuthorityEffect: None. Reader 2, Team 3. This packet is a kill. Born uniqueness is not a theorem of this draft. Do not convert the kill into a derivation of the Born rule.

## The obstruction

`WDP-CH19-N01` states the nonclaim: Born-quadratic uniqueness is not proved. The Q2 package lists the trace readout as hypothesis (B) and says that Born pairing is supplied, not selected by gauge invariance or by normalization. Chapter 19's adapter text says the rule `p_o = tr(E_o ρ)` is the declared readout, not a derived one.

The data this packet may carry are a weight `1` and an ordered pair `(9/25, 16/25)`. They are two records.

- `9/25 + 16/25 = 1`.
- `1 ≠ 9/25`.
- A scalar is not an ordered pair.

Writing both records down does not select a readout. Normalization to `1` holds for the pair, and the scalar is already `1`. Those facts are bookkeeping. The monograph's own diagonal mass-ledger map produces a diagonal matrix from nonnegative masses and says that device does not derive Born uniqueness.

The three correlator tuples from the other packets are not this selection either. They share a CHSH sum `14/5` and remain different lists. A shared sum of correlators does not choose a probability rule.

## Where the same numerals already fail to select

Section 19.12 takes `w = (3/5, 4/5)` and records `⟨w, w⟩ = (3/5)^2 + (4/5)^2 = 9/25 + 16/25 = 1`. On the input `(1, 0)`, the Lüders instrument's outcome `0` has weight `1`, and the post-measurement vector is `(1, 0)`. The measure-and-prepare instrument uses the same effects and leaves `(3/5, 4/5)`. Equal outcome weights, unequal post-states. The weight `1` and the squares `(9/25, 16/25)` both occur in that argument. The argument's conclusion is that a POVM does not determine the instrument, not that the squares are the unique lawful readout.

`born_rule_nonselection_gen_wdp_65` is a different obstruction, already named as nonselection. On the dimension-two sharp qubit fixture the cleared deformed readout is `2 + lam`, hence `4` at `lam = 2` and `3` at `lam = 1`, with `3 ≠ 4`. On the dimension-one sharp frame the cleared value is the constant `2` for every `lam`. A family that matches one parameter and misses another is not a uniqueness theorem. The constant full weight at dimension one does not pick the parameter.

## What the parties can check

- The pair sums to `1`, and the scalar `1` is not the component `9/25`.
- The monograph labels Born-quadratic uniqueness as a nonclaim.
- The deformed-readout integers `3` and `4` differ.
- Nothing in those checks names a unique map from weights to a trace formula.

## What the check does not support

It does not support Born uniqueness, Gleason's theorem, or the sentence "these weights are the Born rule." It does not support reading `14 * 14 < 8 * 25` as a density matrix. It does not support reading `chsh(1, 1, 1, −1) = 4` as the quantum bound. It does not attain `2√2`. The diagonal presentation `diag(9/25, 16/25)` would still be the bookkeeping map of section 4.2.2 applied to one particular ledger. That section says the map does not derive Born uniqueness. This packet does not even form that matrix. The pair is data.

## Sources opened

- `atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme.md`, lines 1268 (the diagonal ledger does not derive Born uniqueness), 7608–7616 (`WDP-CH19-N01`), 7945–7946 (the trace rule is declared, not derived), and 7956–8016 (weights `1` and `9/25 + 16/25`, two instruments, one POVM).
- `atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/derivations/ch18_o01_q2_reconstruction_package.md`, lines 39–46 (Born pairing supplied as hypothesis (B)).
- `fm/lean/WitnessedDifference/WdpBatch3.lean`, lines 595–617 (`born_rule_nonselection_gen_wdp_65`).
- `documentation/grok_passes/grok_passes_5_plus_results.md`, lines 23 and 153 (Born uniqueness stays open; nonselection is not a found uniqueness theorem).
