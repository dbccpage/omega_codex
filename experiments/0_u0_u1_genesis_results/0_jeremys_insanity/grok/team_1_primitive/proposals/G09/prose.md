# G09

AuthorityEffect: none. This note does not supersede a DAG row or a file under `fm/lean`.

## What the parties can check

Start from `(false, false)` and switch the right factor to get `(false, true)`. Compare one coordinate by Boolean inequality. `false` is the zero result: the selected bits matched.

The left-coordinate comparison of this pair returns `false`. The right-coordinate comparison returns `true`. The switch changes the right comparison and does not change the left comparison. The same panels, the same zero test, and a different selected coordinate are enough for the two verdicts to differ.

That is the finite fact in `fm/lean/WitnessedComparison.lean` lines 35–63, restricted to this pair and these two readers. Diagonal zero for the left reader is available there and is not required for this pair's two results.

## What the check does not support

It does not support a switch of an arbitrary factor. Replace the left factor instead, passing from `(false, false)` to `(true, false)`. The left comparison then returns `true` and the right comparison returns `false`. Which factor moved is a term.

It does not support "the panels are equal," "no decoder exists," or "a party who ignores a coordinate is blocked." Those are other checks. Equal left bits are not equal pairs. This packet does not supply a target color, a presentation onto a report of colors, or a zero test on colors, so it is not a black-wall theorem.
