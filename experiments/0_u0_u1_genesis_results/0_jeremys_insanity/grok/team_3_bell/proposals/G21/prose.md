# G21. `chsh(1, 1, 1, -1) = 4`

AuthorityEffect: None. Side draft under `grok/team_3_bell/proposals/G21/`. It does not discharge a DAG row, a register row, or a frozen archive sentence.

## Terms

The parties share one functional on four integer correlators, in setting order `(E00, E01, E10, E11)`:

`chsh(E00, E01, E10, E11) = E00 + E01 + E10 - E11`.

The only inputs on this sheet are `1, 1, 1, -1`. No state, no operator, no probability weight, and no hidden-variable table is supplied. The check has force only for that functional and those four inputs.

## What the parties can check

Substitute the four inputs:

`1 + 1 + 1 - (-1) = 4`.

That arithmetic is the whole check. It uses the same sign pattern as the weight functional in `C:\Users\a343o\source\repos\omega_codex_1\atlas\archive\001_witnessed_difference_programme\lean4\WitnessedDifference\EmpiricalModel.lean` at lines 736–743, and it does not replay that definition.

A neighboring witness, not this sheet, is `chsh prWeight = 4` at lines 858–863 of the same file. The weights themselves are at lines 783–786. This sheet does not expand those weights and does not import the module.

## What the check does not support

- It does not support a Hilbert product. No factor of two operators is formed. An arithmetic sum is not that product.
- It does not support the classical bound. Lines 757–781 of the same file conclude `chsh weight ≤ 2` for a nonnegative global section on the CHSH cover. The numeral `4` is not that bound.
- It does not support a deterministic local assignment with these four correlators. On outcomes in `{-1, +1}`, the written identity at `C:\Users\a343o\source\repos\omega_codex_1\atlas\archive\001_witnessed_difference_programme\docs\04_roadmap_and_gaps\path_to_bell_and_quantum_computing.md` lines 24–29 puts every deterministic combination in `{-2, 2}`. One explicit sheet, all four outcomes `+1`, has correlators `(1, 1, 1, 1)` and combination `2`.
- It does not support any of the five objects whose combination is `14/5`: the Q2 correlators `(3/5, 3/5, 4/5, -4/5)`, the constant-loss isotropic score, the monograph §19.11 correlators `(4/5, 4/5, 4/5, -2/5)`, the integer comparisons `14*14 < 8*(5*5)` and `14 > 2*5`, or the Wigner tuple `(3/5, 4/5, 4/5, -3/5)`. The rational `4` is not the rational `14/5`.
- It does not support Tsirelson attainment or Born uniqueness. `C:\Users\a343o\source\repos\omega_codex_1\atlas\archive\001_witnessed_difference_programme\lean4\WitnessedDifference\ReconstructionClassification.lean` lines 1–3 say the general rational positivity and Tsirelson operator theorem is not mechanized there. Line 18 is the different integer comparison `(4 : Int) * 4 > 8`.
- Equal combination values do not identify models. This sheet's value is `4`. Another sheet may combine to `14/5`. Sharing a functional does not make the input rows the same row.
