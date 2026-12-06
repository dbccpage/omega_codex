# G19 — statement, hypotheses, countermodel

## Statement

In `fm/lean/FiniteDistinction.lean`, namespace `Wd2`, the five names

\[
\mathrm{related\_refl},\;
\mathrm{related\_symm},\;
\mathrm{related\_trans},\;
\mathrm{related\_mono},\;
\mathrm{related\_stable}
\]

are five declarations, at lines 29, 41, 56, 72, and 99. There is no sixth declaration named `WD2-T1`.

## Hypotheses

Each of the five binders, as opened, takes `observe : Nat → Nat`, `update : Nat → Nat → Nat`, and `alphabet : List Nat`, and then a horizon and states. The relation is the one defined at lines 10–15 of the same file: horizon 0 is agreement of observations, and a later horizon also demands agreement after every one-symbol update.

The prose row `WD2-T1` in `wd2_claim_ledger.md:6` cites those five names and no further Lean name. Citing a row identifier is not introducing a declaration.

## What is not claimed

The file is not claimed to contain only five theorems. `related_observe_eq` at line 446 is one other declaration. The ledger rows `WD2-L1` and `WD2-T2` through `WD2-T6` name still other declarations. None of those facts creates a declaration whose name is `WD2-T1`.

## Countermodel

The stronger reading "a sixth theorem, named `WD2-T1`, remains to be proved" fails because that name is not a missing goal in the file. The ledger's evidence for the prose row is the five declarations already present.

Adding `theorem WD2-T1` would be a new alias. An alias is not forced by the existence of the five proofs, and it is not required in order to have proved the five statements. The countermodel to the demand for a sixth proof is the opened file: five named declarations, and no declaration of the sixth name.

A second stronger reading also fails. "The five names are absent, so `WD2-T1` is unproved" contradicts lines 29–114, where the five proofs are written. Absence of the alias is not absence of the five theorems.
