# Opposition to G29

AuthorityEffect: None. This note attacks the kill packet and attacks every reading on which `14/5` attains Tsirelson's `2√2` or selects the Born rule. Do not convert the kill into a positive membership theorem.

Reader 2's `prose.md` and `math.md` were not on disk. The attack is against `Witness.lean` and `example.py` in this directory, and against the brief's kill.

## What was filed

`Witness.lean` states one integer theorem, `(14 : Int) * 10 < 29 * 5`, that is `140 < 145`. The module comment says no statement of `2 * sqrt 2` is proved and that the integer comparison is not Tsirelson attainment.

`example.py` asserts the float comparison `(14 / 5) < (2 * 1.4143)`, comments that this is a decimal comparison and not a proof of the quantum set, asserts `14 * 10 < 29 * 5`, and asserts that the literal string `"14*10 < 29*5"` does not contain the substring `"sqrt"`.

## Attacks

1. **The float line is the dangerous positive inequality.** `14/5 = 2.8` and `2 * 1.4143 = 2.8286`, so the float assertion can pass, and the brief allows it only when it is labeled a decimal comparison. The label is present in the docstring and in the comment on that line. Strip the label and the same assertion reads as "14/5 lies under the quantum bound." That reading is refused. Monograph §19.11, lines 7885–7886, says a value below `2√2` does not by itself place a model in the quantum set. The §19.11 row is the witness: its combination is `14/5`, and the monograph still refuses the quantum-set reading.

2. **`1.4143` is on the high side of `√2`.** `1.4142^2 = 1.99996164`, which is strictly below `2`, and `1.4143^2 = 2.00024449`, which is strictly above `2`. So `√2` lies strictly between `1.4142` and `1.4143`, and `2 * 1.4143` is strictly above `2√2`. A number strictly between `2√2` and `2 * 1.4143` satisfies the filed float inequality and exceeds the Tsirelson constant. Therefore `14/5 < 2 * 1.4143` does not prove `14/5 < 2√2`. The float line is not a proof of the bound, not a proof of the quantum set, and not attainment. Attainment would be equality with `2√2`, which a strict inequality does not state.

3. **The integer theorem is a third comparison, not the float line and not the squared gap.** `140 < 145` is `14/5 < 29/10`, that is `14/5 < 2.9`. And `(29/10)^2 = 841/100 = 8.41`, which is not `8`. So `29/10` is not a rational proxy for `2√2`. The cleared form of the labeled decimal, if `1.4143` means `14143/10000`, would be `14/5 < 14143/5000`, that is `14 * 5000 < 14143 * 5`, that is `70000 < 70715`. The filed theorem is not that comparison. The squared gap already stated elsewhere as `14 * 14 < 8 * (5 * 5)`, that is `196 < 200`, is also not this theorem. Three true inequalities are not one statement. In particular, `196 < 200` does not name `√2`. `ReconstructionClassification.lean` lines 1–3 say the operator theorem is not mechanized there, and the comment on line 20 must not be used to upgrade line 21 into attainment.

4. **The string assertion does not inspect the packet.** `"sqrt" not in "14*10 < 29*5"` is true of that literal and would stay true if a square root were added to `Witness.lean`. It is not an obstruction. The obstruction that is actually in the Lean file is narrower: the only theorem is `140 < 145`, and that statement does not contain a square root. That refuses attainment inside this file. It does not prove that no rational squares to `8`, and it does not prove that no quantum model attains `2√2`. The brief's kill is "no packet attains `2√2`," not "the bound is false in quantum theory." Converting the kill into "Tsirelson is false" or into "14/5 is a quantum value" is forbidden. The audit row at monograph lines 7833–7834 keeps the bound conditional on supplied Hilbert, observable, tensor, and trace hypotheses, and keeps selection of those hypotheses open.

5. **Born uniqueness is not hiding in the gap under `8`.** A comparison of `14/5` with a decimal or with `29/10` does not mention a state-effect pairing. `WDP-CH19-N01` at line 7616 says Born-quadratic uniqueness is not proved. The Q2 receipt stores `chsh` as `14/5` and stores probabilities such as `9/20` and `1/20`; those strings are not a uniqueness theorem, and this kill packet does not cite them. A CHSH numeral is not a selection of the trace rule.

6. **No Hilbert product is in the file.** Nothing multiplies `Z` or `X`. The kill must not be "saved" by computing a Tsirelson-attaining state that this draft did not ask for and did not multiply.

## What still stands

As a kill, the packet stands only in this sense: it does not state `2√2`, it labels the float line as a decimal comparison, and `140 < 145` is not attainment. The float assertion is not broken as a decimal comparison of `2.8` with `2.8286`. It is broken as soon as it is used as a proof of `14/5 < 2√2`, of quantum-set membership, or of attainment.

## Readings that fall

- "`14/5 < 2 * 1.4143` proves the quantum bound." The constant sits above `√2`.
- "`140 < 145` is Tsirelson attainment." It compares `14/5` with `2.9`, whose square is `8.41`, not `8`.
- "`196 < 200` attains `2√2`." A strict gap is not an equality, and it names no model.
- "Being below the bound selects the Born rule." The monograph lists both as open, on different rows.
