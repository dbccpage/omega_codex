# Opposition to G27

AuthorityEffect: None. This note tries to break the constant-loss packet. It does not treat a shared score of `14/5` as one model, as Tsirelson attainment, or as Born uniqueness.

Reader 2's `prose.md` and `math.md` were not on disk. The attack is against the brief and against `Witness.lean` and `example.py` in this directory.

## What was filed

`Witness.lean` stores `constantLoss` as four copies of the pair `(3, 20)` and `q2Correlators` as the pairs `(3, 5), (3, 5), (4, 5), (-4, 5)`. It asserts the 4-tuples of pairs differ, and it asserts `3 * 5 ≠ 3 * 20`, so the first components differ as rationals and not only as unreduced pairs.

`example.py` asserts that the length-4 sequence of `3/20` differs from `(3/5, 3/5, 4/5, -4/5)`.

The loss comes from `C:\Users\a343o\source\repos\omega_codex_1\fm\lean\Archive\RationalChshGluing.lean` line 178: `isotropic` is `fromLoss` of the constant `3/20`. Line 293 records `score isotropic = 14/5`. Lines 14–17 and 23 define `wins`, `fromLoss`, and `score`.

## Attacks

1. **A score comparison does not separate them, and this packet must not switch to one.** `score isotropic = 14/5` and the Q2 sum is `14/5`. An assertion `14/5 ≠ 14/5` would fail. The filed assertions compare sequences, which is what the brief asks. If a rewrite compares only the scores, the packet no longer shows that the loss is not the Q2 row. Equal scores are the trap, not the distinction.

2. **`3/20` is a loss parameter, not a correlator.** Read `fromLoss` at lines 175–176 with the constant loss `3/20`. A winning cell gets `(1 - 3/20)/2 = 17/40`. A losing cell gets `(3/20)/2 = 3/40`. The predicate `wins` at lines 14–15 holds when `xor(a, b)` equals `x && y`. Using correlation `+1` on agreement and `-1` on disagreement, the same convention as `correlation` in `EmpiricalModel.lean` lines 732–734:

- On contexts `00`, `01`, and `10`, agreement is the win. `P(agree) - P(differ) = 17/20 - 3/20 = 7/10`.
- On context `11`, disagreement is the win. `P(agree) - P(differ) = 3/20 - 17/20 = -7/10`.

The induced correlators are `(7/10, 7/10, 7/10, -7/10)`. Their combination is `7/10 + 7/10 + 7/10 - (-7/10) = 14/5`, which matches the archived score, and the row is neither `(3/20, 3/20, 3/20, 3/20)` nor `(3/5, 3/5, 4/5, -4/5)`. This derivation uses the table definitions above. It does not multiply a Pauli matrix. A packet that calls the constant `3/20` "the isotropic correlators" is false. The filed code calls it `constantLoss`, so this attack does not break the filed text. It breaks the inflated name.

3. **The sixteen cells are a third sequence.** Isotropic cells take only the values `17/40` and `3/40`. The Q2 receipt at `q2_reconstruction_package_receipt.json` lines 21–38 stores `2/5`, `1/10`, `9/20`, and `1/20`. Cross-multiplying, `17/40 ≠ 2/5` because `17 * 5 = 85` and `2 * 40 = 80`. The cell sequences differ. The filed Python comparison of the loss row with the correlator row does not by itself say this. That is a gap in scope, not a false equality. The brief's required comparison is the one that was filed.

4. **Pair encoding.** Inequality of integer pairs can hold for two writings of the same rational, such as `(6, 40)` and `(3, 20)`. The extra theorem `3 * 5 ≠ 3 * 20` blocks that escape for the first component: `15 ≠ 60`, so `3/20 ≠ 3/5`. The attack from unreduced pairs does not break the filed first-component theorem.

5. **Tsirelson attainment.** The shared score `14/5` is not `2√2`, and `score isotropic = 14/5` is a theorem about `score` of a rational table, not an operator bound. Monograph lines 7885–7886 already refuse to place a `14/5` fixture in the quantum set merely because the value sits below `2√2`. The isotropic file's score line does not name `√2`. Treating this packet's `3/20` row as attainment would invent both a constant and a product the file does not contain.

6. **Born uniqueness.** A constant loss and a correlator 4-tuple are not a selection of `tr(ρ E)`. Normalization of the isotropic rows is a different theorem (`archived_uniform_singles` and `ValidRows` in the same gluing file). The filed packet does not cite them and does not select a readout. `WDP-CH19-N01` remains a nonclaim.

## What still stands

`(3/20, 3/20, 3/20, 3/20) ≠ (3/5, 3/5, 4/5, -4/5)` stands, and `3/20 ≠ 3/5` stands by `15 ≠ 60`. The induced row `(7/10, 7/10, 7/10, -7/10)` is a further witness that one score `14/5` covers more than one sequence.

## Readings that fall

- "Constant loss `3/20` is the Q2 correlator tuple." The filed inequality blocks it.
- "Equal scores identify the isotropic table with Q2." Both scores can be `14/5` while the loss row, the induced correlators, and the Q2 row are three sequences.
- "`14/5` here attains Tsirelson or selects Born." Neither the loss nor the score is that theorem.
