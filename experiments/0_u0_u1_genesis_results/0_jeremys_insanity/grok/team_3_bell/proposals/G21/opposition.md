# G21 opposition

AuthorityEffect: None. Reader 2 against the G21 packet. The target claim is the integer identity `chsh(1, 1, 1, −1) = 4`.

## What does not break

If the packet states only

```text
chsh(1, 1, 1, −1) = 1 + 1 + 1 − (−1) = 4
```

as integer arithmetic, the identity stands. `EmpiricalModel.lean` records `chsh 1 1 1 (-1) = 4` by `decide`. The same file records that no `IsBinaryPM1` global assignment realizes the four products `(1, 1, 1, −1)`, and that every such assignment has `chshInt` in `[-2, 2]`. Those are further integer facts about deterministic sign patterns. They are not required to add four integers, and they do not injure the addition.

## What breaks

**`4` is not the quantum bound.** The conditional quantum statement opened in the monograph is `WDP-CH19-O02`: under separately supplied finite Hilbert density states, local Hermitian dichotomic observables, and trace pairing, `S^2 ≤ 8`, which excludes the PR value. The cleared comparison in `ReconstructionClassification.lean` is `(4 : Int) * 4 > 8`. A number whose square sits strictly above `8` is not the upper bound that says squares are at most `8`. Calling `chsh(1, 1, 1, −1) = 4` the quantum bound deletes that gap and deletes the hypotheses of `WDP-CH19-O02`.

The neighboring Gemini notebook, at the sentence on the table `(1, 1, 1, −1)`, places that table in a range "up to Tsirelson's `2√2` or algebraic `4`." That sentence is not a source for G21. It runs the classical violation, the conditional quantum bound, and the algebraic value `4` together. This draft does not. Attainment of `2√2` is not a theorem here, and `4` is not that bound.

**The sign pattern is not every pattern of four units.** Passes 0–4 record that one CHSH orientation on `(1, 1, −1, 1)` misses the orientation that yields `4`. The combination `1 + 1 + (−1) − 1` is `0`, not `4`. An identity at one sign pattern is not a bound for all patterns.

**The sum is not an operator product.** `def chsh` is `e00 + e01 + e10 - e11` on integers. It does not multiply Pauli matrices. An arithmetic sum is not that product. If the packet derives `4` by multiplying local observables on a state, that is a different construction from the definition that was opened, and it is not what the integer identity says.

**`14 * 14 < 8 * 25` is not a density matrix, and it is not this identity.** That comparison is `196 < 200`. It does not mention the four inputs `1, 1, 1, −1`, and it has no matrix entries. The PR square comparison goes the other way: `16 > 8`. Using either inequality as `ρ` adds a type the theorem does not have.

## Narrow remainder

The parties can check a sum of four integers and, if the packet includes the file's other theorems, the separation between that sum and the global sign patterns bounded by `2`. They cannot check a quantum bound, a density matrix, or Tsirelson attainment from this identity.

## Sources opened

- `fm/lean/EmpiricalModel.lean`, lines 88–105 and 153–173.
- `fm/lean/Math/WitnessedDifference/ReconstructionClassification.lean`, lines 18–23.
- `atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme.md`, lines 7147 and 7891–7896.
- `documentation/grok_passes/grok_passes_0-4_results.md`, line 239.
- `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/gemini/jeremys_insanity.md`, line 167.
