# G09

## Statement

Let `before = (false, false)` and `after = (false, true)`.

Let `fstComparison p q = (Prod.fst p) != (Prod.fst q)` and `sndComparison p q = (Prod.snd p) != (Prod.snd q)`.

Then `fstComparison before after = false` and `sndComparison before after = true`.

## Hypotheses

The right factor is the factor that changes. The comparison is inequality of the one selected coordinate, and `false` records a match. No symmetry, transitivity, offer, or decoder is used. The result is two bits on one ordered pair, not a claim about every pair in `Bool × Bool`.

## Countermodel

The stronger reading says that switching either factor leaves the left comparison at `false` and flips the right comparison.

Let `leftSwitched = (true, false)`. Then `fstComparison before leftSwitched = true` and `sndComparison before leftSwitched = false`. The left switch does the opposite of the right switch. The factor that moves has to stay in the statement.
