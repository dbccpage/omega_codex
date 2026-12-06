# G07

## Statement

Let `a = (false, false)` and `b = (false, true)`. Let the transcript be `t(p) = Prod.fst p`.

Then `t(a) = t(b)`, `Prod.snd a ≠ Prod.snd b`, and `a ≠ b`. There is no function `record` from `Bool` to `Bool × Bool` such that `record (t(a)) = a` and `record (t(b)) = b`.

## Hypotheses

The pair is the pair above. The transcript stores only the first factor. "Record both inputs" means one function of that stored bit returns each input on its own bit. No other coordinate is stored. No warrant, replay history, or color carrier is supplied.

## Countermodel

The stronger reading says that every transcript which keeps only one factor fails this test.

Let `u(p) = Prod.snd p`, and define `record false = (false, false)` and `record true = (false, true)`. Then `record (u(a)) = a` and `record (u(b)) = b`. The second factor separates the pair, so a store of that factor can return both inputs. The refusal belongs only to a store of the shared first factor.
