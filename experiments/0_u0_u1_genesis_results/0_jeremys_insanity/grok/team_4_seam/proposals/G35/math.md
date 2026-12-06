# G35 — statement, hypotheses, countermodel

## Statement

Let a record be the six-tuple `(R, J, Perm, Proc, Appeal, standing)` of Bools. Let the stored record be

```text
(true, false, true, false, false, false),
```

with the last coordinate the standing bit. The first five coordinates are present. The standing coordinate equals `false`. No operation in the statement sends that coordinate to `true`.

## Hypotheses

The six coordinates are independently written Bools. Possession is the presence of the first five. Setting standing would be a function whose output coordinate is `true`. No such function is applied. Equality is Bool equality. No enforcement map, digest, court, or execution of CODA, Prime, or DDC is a term. `GEN-WDP-O05` is not a hypothesis that has been discharged.

## Countermodel

countermodel: define `standingOf(R, J, Perm, Proc, Appeal) = true` whenever the five fields are present, and apply it to the stored five.

obstructs: the inference from "the five fields are in hand" to "the standing bit is set." The stored sixth coordinate remains `false`. A function that ignores the stored bit and returns `true` is a different operation, and running it is not what this statement does.
