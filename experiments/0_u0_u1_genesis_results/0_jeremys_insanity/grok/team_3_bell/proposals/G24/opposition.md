# G24 opposition

AuthorityEffect: None. Reader 2 against the G24 packet. The target claim is the Q2 sum `3/5 + 3/5 + 4/5 − (−4/5) = 14/5`.

## What does not break

The rational arithmetic stands:

```text
3/5 + 3/5 + 4/5 − (−4/5) = 14/5.
```

The receipt stores the tuple `(3/5, 3/5, 4/5, −4/5)` and the field `chsh` equal to `14/5`. The Q2 note writes the same four-term sum. Adding the stored rationals does not require a new matrix product.

## What breaks

**The sum is not an operator product.** The brief forbids multiplying Pauli matrices unless the packet builds the four numbers from those operators. `def`-level addition of four rationals does not. The receipt also stores the direction string `Z,X,(3Z+4X)/5,(3Z-4X)/5`. That string is a label on the package. If G24 treats the arithmetic line as a trace computation of `A_x ⊗ B_y` on the Bell projector, the packet has changed its claim. The sum can be checked with no product. The product, if it were checked, would be a different check, and this opposition does not perform it.

**The sum does not identify the three correlator tuples.** These are different objects that can share a sum:

```text
Q2     = (3/5, 3/5, 4/5, −4/5),    S = 14/5
S19    = (4/5, 4/5, 4/5, −2/5),    S = 14/5
Wigner = (3/5, 4/5, 4/5, −3/5),    S = 14/5
```

`Q2 ≠ S19` at the first coordinate `3/5 ≠ 4/5`. `Q2 ≠ Wigner` at the second coordinate `3/5 ≠ 4/5`. The constant-loss sequence `(3/20, 3/20, 3/20, 3/20)` is a fourth sequence whose table score is also `14/5`, and `3/20 ≠ 3/5`. Equal sums are the reading that fails.

**`14/5` is not the quantum bound, and `chsh(1, 1, 1, −1) = 4` is not the quantum bound.** The receipt records `chsh_squared` `196/25` and `operator_square_slack` `4/25`. The square is strictly below `8`. That is not attainment of `2√2`. The monograph's section 19.11 tuple has the same sum and is not placed in the quantum set by the inequality "below `2√2`." The integer identity `chsh(1, 1, 1, −1) = 4` is a different value: `14/5 ≠ 4`. Its square comparison is `16 > 8`, so `4` is not the conditional bound `S^2 ≤ 8` either.

**`14 * 14 < 8 * 25` is not a density matrix and is not this tuple.** It is the cleared gap `196 < 200` corresponding to the slack `4/25`. It does not display `(3/5, 3/5, 4/5, −4/5)`, and it does not display matrix entries. The Bell projector written in the Q2 note is a declared state under hypotheses (H), (O), (S), and (B). Those hypotheses are not the integer inequality. Copying the inequality onto that projector, or copying the projector onto the inequality, identifies records the pass note keeps apart.

## Narrow remainder

The parties can check one rational sum on the stored Q2 tuple. They cannot check that the tuple is the only 14/5 object, that the sum was an operator product, that `4` is the quantum bound, or that `196 < 200` is a density matrix.

## Sources opened

- `atlas/archive/001_witnessed_difference_programme/evidence/q2_reconstruction_package_receipt.json`, lines 14–20 and 39–42.
- `atlas/archive/001_witnessed_difference_programme/docs/01_substantiated/derivations/ch18_o01_q2_reconstruction_package.md`, lines 104–131.
- `atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme.md`, lines 7880–7886.
- `fm/lean/Math/WitnessedDifference/ReconstructionClassification.lean`, lines 18–23.
- `fm/lean/EmpiricalModel.lean`, lines 160–161.
- `code/rust/wdp/dag_witnesses.rs`, lines 453–456.
- `fm/lean/Archive/RationalChshGluing.lean`, lines 178 and 293–294.
