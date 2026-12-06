The stated comparison survives, and the break of that sentence fails. Let the panels be `a = (false, false)` and `b = (false, true)`. Compare one projection by inequality, and count `false` as zero, as in the switch comparison (`fm/lean/WitnessedComparison.lean` lines 35–41 and 50–63).

The first components are both `false`, so `false != false` is `false`. That result is the same result as the self-comparison of `a` on the first component. Switching the right factor does not change the first-component comparison.

The second components are `false` and `true`, so `false != true` is `true`. The self-comparison of `a` on the second component is `false`. Switching the right factor changes the second-component comparison from zero to not zero.

Three wider readings fail on the same four bits.

If both projections changed, the first-component result would be `true`. It is `false`.

If neither projection changed, the second-component result would be `false`. It is `true`.

If an unchanged first-component comparison meant the panels were the same input, `a` would equal `b`. The second components `false` and `true` refuse that. The miss is the unread coordinate, not equality of the panels (`fm/lean/WitnessedComparison.lean` lines 50–63).

A left-factor switch, from `(false, false)` to `(true, false)`, is a different pair. It changes the first-component comparison and leaves the second at zero. The claim does not say that every one-bit switch has the right-factor effect. Read that way, the left-factor pair is the countermodel.
