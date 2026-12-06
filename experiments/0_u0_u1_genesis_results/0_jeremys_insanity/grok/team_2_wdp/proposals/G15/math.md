# G15 — statement

Let two interpretations be the constant functions

- `With.verify(r) = true`, `With.jurisdiction(r) = true`, `With.appeal(r) = true`;
- `Without.verify(r) = true`, `Without.jurisdiction(r) = false`, `Without.appeal(r) = false`.

For every `r : Nat`,

`With.verify(r) = true`, `Without.verify(r) = true`,

`With.jurisdiction(r) ≠ Without.jurisdiction(r)`, and

`With.appeal(r) ≠ Without.appeal(r)`.

Both verifiers ignore `r`. The statement has no hash and no jurisdiction argument.

## Hypotheses

The only Term is that the two interpretations are these six constant functions. The theorem is one `r` at a time, and the value does not depend on which `r` was supplied.

## Countermodel

Stronger reading: for any interpretation, a true receipt check is independent of the jurisdiction bit, as in a hash check `Verify(R, J)` that returns the same bit for every jurisdiction.

Define a third interpretation by `verify(r) = jurisdiction(r)`, with `jurisdiction(r) = false` and `appeal(r) = false` for every `r`. Pair it with `With`.

Then `With.verify(r) = true` and the third verification is `false`. They differ. The jurisdiction bits also differ. Receipt agreement failed because this verifier was defined to be the jurisdiction bit.

Nothing in that pair is a digest. Changing `r` does not change any of the six constant functions in the original statement, so `r` is not playing the role of a hashed receipt.

## What the countermodel obstructs

It obstructs the inference from one pair of constant-true verifiers to a schema "verification does not depend on jurisdiction," and it obstructs reading the theorem as hash invariance. Independence here is a fact about two named inhabitants. Appeal is not held fixed: the same pair makes the appeal bits differ. The split does not discharge `GEN-WDP-O05`.
