# G10

Kill. The statement below is finite separation only. It is not a black-wall theorem.

## Statement

Let one row be report `false` and decision `false`. Let the other row be report `false` and decision `true`.

The reports are equal. The decisions are unequal. There is no `f : Bool → Bool` such that `f` sends the first report to the first decision and the second report to the second decision.

No name in this statement is a wall, a color, a target carrier, or a presentation.

## Hypotheses

The two rows are supplied as report bits and decision bits. Nothing else is supplied. In particular there is no blue carrier, no red carrier, no map from configurations to reports, and no zero test on colors.

## Countermodel

The stronger reading says these rows are a black-wall theorem, or says that equal reports force equal decisions.

The second claim fails on the rows themselves: both reports are `false`, and the decisions `false` and `true` differ. That is the finite separation, and it is the Python assertion of the kill.

The first claim fails because a wall theorem, in the sense killed for this draft, is the sentence that two equal black reports are two target goals. These hypotheses do not include a target, a color, or a zero test that could make that sentence a statement. The rows witness unequal decisions beside equal reports. They do not witness the wall, and this packet must not declare it.
