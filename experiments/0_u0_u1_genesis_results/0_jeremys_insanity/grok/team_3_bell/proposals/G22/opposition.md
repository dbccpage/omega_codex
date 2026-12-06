# G22 opposition

AuthorityEffect: None. Reader 2 against the G22 packet. The target claim is the integer comparison `(14 * 14) < 8 * (5 * 5)`.

## What does not break

The comparison itself stands. `rational_quantum_witness_bound` is `(14 : Int) * 14 < 8 * (5 * 5)` by `decide`, that is `196 < 200`. Equivalently, `(14/5)^2 < 8`. The file header says the general rational positivity/Tsirelson operator theorem is not mechanized there. The theorem that is mechanized is this integer fact and, as a different declaration, `(14 : Int) > 2 * 5`.

## What breaks

**`14 * 14 < 8 * 25` is not a density matrix.** A density matrix is a positive semidefinite operator of trace one, or a declared table of matrix entries with those hypotheses. The theorem has two integers and a strict order. It has no entries, no trace, and no positivity predicate. The optional later note on `tfq_0595` in the pass record says the same thing in the other direction: the two `decide` theorems are `14 * 14 < 8 * 25` and `14 > 10`, not `ρ` and not the sixteen cells. Reading the inequality as `ρ` is the reading that fails.

The monograph's diagonal mass ledger does build a diagonal matrix from a probability vector, and then says that bookkeeping does not derive Born uniqueness. G22 does not even have a probability vector. There is nothing to place on a diagonal.

**The inequality is not the quantum bound, and `chsh(1, 1, 1, −1) = 4` is not the quantum bound.** `196 < 200` is a gap under the square `8`. A gap is not an attained bound `2√2`, and it is not an upper bound of `4`. The PR identity `chsh 1 1 1 (-1) = 4` satisfies `4 * 4 > 8`, which is the next theorem in the same file, `pr_violates_quantum_squared_bound`. The value `4` lies outside the square comparison that G22 clears. Calling `4` the quantum bound contradicts `16 > 8`. Calling G22's inequality that bound contradicts the fact that it does not name a correlation.

**The inequality is not one of the three correlator tuples.** Q2 `(3/5, 3/5, 4/5, −4/5)`, section 19.11 `(4/5, 4/5, 4/5, −2/5)`, and Wigner `(3/5, 4/5, 4/5, −3/5)` each have CHSH sum `14/5`, so each has square `196/25`, which is what the cleared comparison talks about. The comparison does not record the four coordinates. The three tuples are pairwise unequal, so no one of them is picked out by `196 < 200`. Section 19.11 has this square and is a mixture the monograph refuses to place in the quantum set merely because the value sits below `2√2`. The same numerical gap is therefore not a certificate of the quantum set.

**It is not the other inequality.** `14 > 2 * 5` compares `14` with `10`. A packet that collapses the two `decide` theorems into one sentence has changed the statements. The PR numbers satisfy `4 > 2` and fail `4 * 4 < 8`. One comparison can hold while the other fails, once the numerator is allowed to change. They are not one object.

## Narrow remainder

The parties can check `196 < 200`. They cannot check a matrix, a quantum-set membership, an identification of the three tuples, or a quantum bound equal to `4`.

## Sources opened

- `fm/lean/Math/WitnessedDifference/ReconstructionClassification.lean`, lines 1–23.
- `fm/lean/EmpiricalModel.lean`, lines 160–161.
- `atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme.md`, lines 1268 and 7880–7886.
- `documentation/grok_passes/grok_passes_5_plus_results.md`, lines 22 and 127–128.
