# G31 — statement, hypotheses, countermodel

## Statement

Let the carrier be the two-element set `{0, 1}`. Let the report of both elements be one shared value `r`, and let the decisions be `no` on `0` and `yes` on `1`, with `no ≠ yes`. There is no function `f` from the set of report values to the set of decisions such that `f(r)` equals the decision of both rows.

## Hypotheses

The table above is the whole carrier. Report equality is equality of the report entries the parties wrote. A decoder may use only the report entry. Both rows must match. No choice of representatives, no surjectivity assumption, and no kernel axiom is a term. `propext`, `Classical.choice`, and `Quot.sound` are not supplied.

## Countermodel

countermodel: replace the second decision with `no`, and leave both reports equal to `r`. The constant function with value `no` matches both rows.

obstructs: the inference from "a two-row table was written" to "no decoder exists." The refusal needs the opposite decisions on one shared report. Agreement of the decisions is a different table, and opposite decisions on two different reports are a different table.
