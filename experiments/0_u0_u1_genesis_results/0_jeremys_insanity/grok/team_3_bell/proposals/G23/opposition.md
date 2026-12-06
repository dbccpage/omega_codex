# G23 opposition

AuthorityEffect: None. Reader 2 against the G23 packet. The target claim is `14 > 2 * 5`.

## What does not break

`(14 : Int) > 2 * 5` is `rational_quantum_witness_nonclassical`, proved by `decide`. It is the comparison `14 > 10`. As a statement about those two integers, it stands. The pass record's phrase `14 > 10` is this comparison, not a second theorem.

## What breaks

**`14 > 2 * 5` is not a density matrix.** Neither side is a matrix. The sentence does not become `ρ` by sitting in a file next to quantum vocabulary. The same refusal covers `14 * 14 < 8 * 25`: that other sentence is also not a density matrix. G23 must not be used as a bridge that turns either inequality into one.

**`14 > 2 * 5` is not the quantum bound, and `chsh(1, 1, 1, −1) = 4` is not the quantum bound.** The inequality says a numerator `14` exceeds the classical number `2` after the denominator `5` is cleared. An excess over `2` is not an upper bound. The conditional upper bound opened as `WDP-CH19-O02` is `S^2 ≤ 8` under hypotheses this inequality does not state. The integer `4` from `chsh(1, 1, 1, −1)` also exceeds `2`, since `4 > 2`, and `4 * 4 > 8`. So "greater than 2" holds for the PR value, which the square bound excludes. If G23 were the quantum bound, the PR value would be inside it. It is not.

**The inequality does not select a tuple.** The three correlator tuples Q2 `(3/5, 3/5, 4/5, −4/5)`, section 19.11 `(4/5, 4/5, 4/5, −2/5)`, and Wigner `(3/5, 4/5, 4/5, −3/5)` all satisfy `5 * S = 14` and therefore all satisfy `14 > 10` after clearing the positive denominator. They are pairwise unequal. A true comparison of `14` and `10` does not say which list produced `14`. The constant-loss isotropic score is a fifth object with the same numeral `14/5` and is not a correlator tuple. The inequality does not mention the loss `3/20`.

**It is not the square comparison.** `14 > 10` can be read off `14` and `2 * 5` without knowing whether `196` and `200` were compared. The theorem statements are two declarations. Identifying them is a further claim, and it is false as an identification of sentences: one sentence contains the factor `8 * (5 * 5)` and the other does not.

## Narrow remainder

The parties can check `14 > 10` written as `14 > 2 * 5`. They cannot check a density matrix, a quantum bound of `4`, or a unique 14/5 object.

## Sources opened

- `fm/lean/Math/WitnessedDifference/ReconstructionClassification.lean`, lines 18–23.
- `fm/lean/EmpiricalModel.lean`, lines 99–105 and 160–173.
- `atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme.md`, lines 7147 and 7880–7886.
- `documentation/grok_passes/grok_passes_5_plus_results.md`, lines 22 and 128.
