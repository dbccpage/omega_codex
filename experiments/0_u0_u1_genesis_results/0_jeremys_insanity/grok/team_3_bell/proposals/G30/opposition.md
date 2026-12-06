# Opposition to G30

AuthorityEffect: None. This note attacks the Born-uniqueness kill and attacks every reading on which `14/5`, or the toy weights, selects the Born rule or attains Tsirelson's `2√2`. Do not convert the kill into "the Born rule is false."

Reader 2's `prose.md` and `math.md` were not on disk. The attack is against `Witness.lean` and `example.py` in this directory, and against the brief's kill.

## What was filed

`Witness.lean` defines two constructors, `oneWeight 1` and `twoWeights 9 25 16 25`, and proves they are not equal by cases on the constructors. The comment says this does not select the Born rule. There is no theorem that mentions a trace, a state, or a family of readouts.

`example.py` stores the same two shapes and asserts they differ. It also asserts `9 + 16 = 25`.

## Attacks

1. **Constructor inequality is a thin obstruction.** Any two different constructors are unequal. The theorem does not say that both shapes are normalized probability data, and it does not quantify over readout rules. The brief's kill is carried by the comment: the data do not select the Born rule. A comment is not a selection theorem and not a non-existence theorem. The kill stands as "this packet does not prove uniqueness." It falls if it is rewritten as "no Born rule exists." Monograph line 7616 is the nonclaim `WDP-CH19-N01`: Born-quadratic uniqueness is not proved. Monograph lines 7945–7946 say the adapter's rule `p_o = tr(E_o ρ)` is declared, not derived. Declaration is not uniqueness, and absence of a uniqueness proof is not a disproof of the declared rule.

2. **Both shapes can be normalized without becoming one rule.** The pair has `9/25 + 16/25 = 1` because `9 + 16 = 25`, which is the Python assertion read as numerators over the stored denominator. The other shape stores the integer `1`, which is already a total mass of `1`. If that integer is read as the two-outcome row `(1, 0)`, then `(1, 0)` sums to `1` and `(1, 0) ≠ (9/25, 16/25)` because `1 ≠ 9/25`. Two normalized rows are data. Normalization holds for both, so normalization does not pick one of them, and neither row is a derivation of a trace.

3. **These weights are not the Q2 cells, and they are not `14/5`.** The Q2 receipt at lines 30–33 stores, for setting `10`, the four strings `9/20`, `1/20`, `1/20`, and `9/20`. Cross-multiplying, `9/25 ≠ 9/20` because `9 * 20 = 180` and `9 * 25 = 225`. The note's own cell formula at `ch18_o01_q2_reconstruction_package.md` lines 137–140 is `p = (1 + ab E)/4`. For `|E| = 4/5` that is `(1 + 4/5)/4 = 9/20` and `(1 - 4/5)/4 = 1/20`, not `9/25` or `16/25`. A sentence that calls `(9/25, 16/25)` the Born probabilities of the `14/5` witness contradicts the receipt. The filed packet does not say that sentence. It must not be added. Separately, `9/25 + 16/25 = 1` is the same arithmetic as `(3/5)^2 + (4/5)^2 = 1`, which the Q2 note at line 122 uses so that the declared local operators square to `I`. An involution identity is not an outcome distribution. This opposition did not multiply those operators. It compared stored strings and the note's own scalar identity.

4. **`GEN-WDP-65` is nonselection, and the dimension-one collapse is not uniqueness.** `born_rule_nonselection_gen_wdp_65` at `C:\Users\a343o\source\repos\omega_codex_1\fm\lean\WitnessedDifference\WdpBatch3.lean` lines 595–604 states, on the dimension-two frame, `deformedProbability 2 = 4` and `deformedProbability 1 = 3`, with `3 ≠ 4`, and states that the dimension-one frame is constantly `2`. The file header at lines 15–17 describes the family as an affine readout that is not the trace rule alone. The constant dimension-one value is why the note requires `n ≥ 2` before the family separates. It does not uniquely select the quadratic rule from probability axioms, and a gloss that drops `n ≥ 2` is not the theorem. G30 does not cite this theorem. Citing it as Born uniqueness would invert it. The toy weights `1` and `(9/25, 16/25)` are not the cleared integers `4`, `3`, and `2` of that theorem either.

5. **Tsirelson attainment is not in the toy.** Neither stored shape is the combination `14/5`, and neither is `2√2`. The CHSH numeral `14/5` does not appear. A kill of Born uniqueness that "uses" `14/5` as the reason would be changing the claim: equal CHSH sums already fail to identify the Q2 row, the §19.11 row, and the Wigner row, so that numeral does not identify a readout rule. Monograph lines 7833–7834 keep the Born row and the Tsirelson row as separate open obligations. One toy of two report shapes does not close either row, and it does not attain `2√2`.

6. **No Hilbert product was used to build the weights.** The integers `9, 25, 16, 25, 1` are data. Forming the projector onto `(3/5, 4/5)` and taking a modulus squared would be a product this packet does not perform. Doing that product in order to justify the weights would smuggle the Born rule into a packet whose kill is that the rule was not selected.

## What still stands

The two stored shapes are not equal, and `9 + 16 = 25`. As a kill, that exhibits non-identity of two data rows and, with the comment, refuses to call the non-identity a selection of the Born rule. It does not exhibit a quantified uniqueness statement, and it must not be promoted to one.

## Readings that fall

- "These weights are the Born probabilities of the `14/5` table." The receipt's cells are `9/20` and `1/20`, not `9/25` and `16/25`.
- "`(3/5)^2 + (4/5)^2 = 1` selects the trace rule." It is the note's involution arithmetic.
- "`GEN-WDP-65` is Born uniqueness." The theorem separates a family; at dimension one it does not separate.
- "`14/5` attains `2√2` or is the Born rule." This packet does not contain `14/5`, and the other Bell packets show that the numeral does not pick out one row.
