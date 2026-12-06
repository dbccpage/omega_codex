# G08

## Statement

Let `a = (false, false)` and `b = (false, true)`. Let the attended coordinate be `Prod.fst` and the bystander coordinate be `Prod.snd`.

Then `Prod.fst a = Prod.fst b`, `Prod.snd a ≠ Prod.snd b`, and `a ≠ b`. For every function `party : Bool → Bool`, `party (Prod.fst a) = party (Prod.fst b)`. The attended comparison `(Prod.fst a) != (Prod.fst b)` is `false`.

## Hypotheses

Both parties read only the first coordinate of these two panels. The difference under test is the inequality of the second coordinates. "Blocks" means that no function of the attended bit reports that inequality. It does not mean that the panels are equal, and it does not mean that the second coordinate is absent from the carrier.

## Countermodel

The stronger reading says the bystander difference is blocked for every party, or that the panels are the same point.

The party `Prod.snd` is a counterexample to the first claim: `Prod.snd a ≠ Prod.snd b`. The panels are a counterexample to the second: `a ≠ b`, which is the same inequality read at the pair rather than through the attended bit. Ignoring the coordinate blocks only the parties whose reading was restricted to the other coordinate.
