# G06

AuthorityEffect: none. This note does not supersede a DAG row or a file under `fm/lean`.

## What the parties can check

The carrier is `Bool`. The comparison returns the left input. A result counts as zero only when that bit is `false`.

Fix the input `false`, and offer both `false` and `true` as alternatives. Both comparisons that start at `false` return `false`, so both count as zero. The comparison that starts at `true` and ends at `false` returns `true`, so it does not count as zero. The two alternatives therefore stay apart in that order, while the fixed input is zero against each of them.

The terms of this check are that comparison, that zero test, and that offer. Symmetry is not one of them. Transitivity is not used.

## What the check does not support

It does not support sameness in both orders. Adding symmetry would send the zero comparison of `false` with `true` back onto `true` with `false`, and the separation would be gone.

It does not support a third carrier point. The live three-point witness keeps symmetry, drops transitivity, and puts nothingness at `2` against `{0,1}` while `0` and `1` stay apart (`fm/lean/PrimitiveVocabulary.lean` lines 41–54). That carrier is `Fin 3`. This packet does not restate it, and it does not call the Bool table that theorem.

Nothingness at `false` still excludes somethingness at `false` on this same offer. The exclusion is the one-step fact at `fm/lean/DifferenceVocabulary.lean` lines 43–47. It is not a black-wall theorem, and it does not identify `false` with `true`. The two raw results `false` and `true` remain different bits.

Host equality on `Bool` is the bookkeeping of the check. It is not a term the parties supplied, and `propext`, `Classical.choice`, and `Quot.sound` are not terms either.
