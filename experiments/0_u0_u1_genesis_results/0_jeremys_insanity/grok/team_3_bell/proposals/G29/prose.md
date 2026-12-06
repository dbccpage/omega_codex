# G29

AuthorityEffect: None. Reader 2, Team 3. This packet is a kill. It does not attain Tsirelson's `2√2`, and it must not be rewritten as a positive theorem that something lies in the quantum set.

## The obstruction

No packet in this draft attains `2√2`.

The three correlator tuples

```text
Q2     = (3/5, 3/5, 4/5, −4/5)
S19    = (4/5, 4/5, 4/5, −2/5)
Wigner = (3/5, 4/5, 4/5, −3/5)
```

are different objects. Each has CHSH sum `14/5`. A shared sum is not the value `2√2`. The Q2 receipt records the square `196/25` and an operator-square slack `4/25`. Slack is a gap. A gap is not attainment.

The integer comparison `14 * 14 < 8 * 25` is the cleared form of `(14/5)^2 < 8`. It is strict: `196 ≠ 200`. It is not a proof that `14/5` equals `2√2`, and it is not a proof that any of the three tuples lies in the quantum set. Section 19.11 uses the same sum `14/5` for a mixture of the PR box, a shared bit, and uniform noise, and says a value below `2√2` does not by itself place that model in the quantum set. That sentence blocks the reading "below the bound, therefore quantum." It also blocks the reading "our rational witness meets the bound."

`chsh(1, 1, 1, −1) = 4` is not this kill's value and is not the quantum bound. The file that clears `196 < 200` also clears `4 * 4 > 8`. The algebraic number `4` sits on the other side of that square comparison.

## What a decimal line is allowed to be

A Python check may evaluate `14/5 < 2 * 1.4143` only as a decimal comparison. The label has to say that. It is not a proof of the quantum set, and it is not a statement about `√2`.

The numeral `1.4143` is `14143/10000`. Its square is `200024449/100000000`, which is not `2`. Twice the numeral is `2.8286 = 28286/10000`. The comparison `14/5 < 28286/10000` clears to `140000 < 141430`. That is a third integer comparison. It is not `196 < 200`, and it is not membership of a correlation in a quantum set. The three tuples remain three tuples on either side of the decimal line; the decimal does not identify them.

## What the parties can check

- `14 * 14 ≠ 8 * 25`, and in fact `14 * 14 < 8 * 25`.
- The receipt slack is the rational `4/25`, not zero.
- `1.4143` squared is not `2`, if the decimal comparison is present at all.
- Section 19.11's mixture has the same sum `14/5` and is not placed in the quantum set by that sum.

## What the check does not support

It does not support a theorem `S = 2√2`. It does not support importing a square bound proved under separately supplied Hilbert, tensor, and trace hypotheses (`WDP-CH19-O02`) and then deleting those hypotheses. It does not support treating the header of `ReconstructionClassification.lean` as if the general rational positivity/Tsirelson operator theorem were mechanized there. The header says it is not. It does not support a density-matrix reading of `14 * 14 < 8 * 25`. It does not select the Born rule.

This kill exhibits the gap and the mislabeling. It does not replace them with an attainment proof.

## Sources opened

- `atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme.md`, lines 7147 and 7880–7886 (`WDP-CH19-O02` states `S^2 ≤ 8` under supplied hypotheses and excludes PR; section 19.11 refuses the "below `2√2`" placement).
- `atlas/archive/001_witnessed_difference_programme/evidence/q2_reconstruction_package_receipt.json`, lines 39–42 (`chsh` `14/5`, `chsh_squared` `196/25`, `operator_square_slack` `4/25`).
- `fm/lean/Math/WitnessedDifference/ReconstructionClassification.lean`, lines 1–4, 18–23 (`pr_violates_quantum_squared_bound` is `(4 : Int) * 4 > 8`; the rational witness theorems are the two strict integer comparisons).
- `fm/lean/EmpiricalModel.lean`, lines 160–161 (`chsh 1 1 1 (-1) = 4`).
- `documentation/grok_passes/grok_passes_5_plus_results.md`, lines 47 and 151–153 (Tsirelson attainment stays open; a recorded `14/5` is not that attainment).
