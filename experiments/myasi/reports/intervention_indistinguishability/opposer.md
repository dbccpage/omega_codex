# Attack

Target claim under attack. From the premise "Whatever remains indistinguishable under an actor's total admitted evidence cannot be uniquely recovered by processing the available evidence alone," the conclusion drawn is: "Candidates remain indistinguishable under every permitted intervention and its resulting observations."

The pair. L and R are distinct candidates. They are not the same object. The actor's total admitted evidence on each is the same report value: E(L) = E(R) = "authorize". The total admitted evidence does not separate L from R. The attack does not treat them as one object, does not rename "admitted evidence," and does not rest on any finite graph check.

## Attempt A -- ask for the record's own name

Intervention. Ask each candidate for the record's own name (equivalently: read a hidden identifier that is the candidate's name).

Observations. On L the observation is "L". On R the observation is "R".

Do they differ? Yes. "L" and "R" are different observations. The intervention separates the pair.

## Attempt B -- a new task whose required answers differ

Intervention. Assign a new task whose required answer is the candidate's own name: the required answer on L is "L", and the required answer on R is "R". The admitted evidence remains E = "authorize" on both; the task is not fixed by that shared report.

Observations. The resulting observation (the required answer produced) is "L" on L and "R" on R.

Do they differ? Yes. The two observations differ. E being the same does not make the required answers the same.

## Attempt C -- a processing step that prints the candidate's name

Intervention. A processing step that prints "L" when the candidate is L and prints "R" when the candidate is R, offered as "processing of the available evidence."

Observations. The printed observation is "L" on L and "R" on R.

Do they differ? Yes. The outputs differ. Calling the step "processing of the available evidence" does not erase the difference. The step uses which candidate is present, not only the shared report "authorize". If the only available input were the admitted evidence value "authorize", this step could not print "L" on one run and "R" on the other, because that input is the same string in both cases. The step therefore is not processing of the admitted evidence alone. It still produces different observations, and those observations do separate L from R.

## Attempt D -- widen "permitted" to any observation at all

Intervention. Permit any observation whatsoever, not only observations fixed by E. In particular permit reading the record's own name, as in Attempt A.

Observations. Again "L" on L and "R" on R.

Do they differ? Yes. Once "permitted" includes observations that are not determined by the already admitted evidence, this pair is separated. The conclusion "remain indistinguishable under every permitted intervention and its resulting observations" is then false for L and R, even though E(L) = E(R) = "authorize".

## What "permitted" would have to mean, and what the unrestricted reading does

A definition of "permitted" that excludes these separating attempts is: an intervention is permitted only when every observation it can return is already fixed by the total admitted evidence, so that whenever E(X) = E(Y), the observation on X equals the observation on Y. Under that restriction, asking for the record's own name, assigning a task whose required answer is the name, printing the name from the candidate rather than from E, and reading any identifier not fixed by E, are all excluded, and the shared value "authorize" does not separate L from R. If "permitted" is not restricted to observations determined by the already admitted evidence -- if it means any intervention someone can perform, or any observation at all -- then the interventions above are permitted, their observations differ ("L" versus "R"), and the target claim is false. The premise only blocks unique recovery by processing the available (admitted) evidence alone. It does not entail indistinguishability under every intervention once "permitted" is left unrestricted. That unrestricted reading is the attack: the conclusion does not follow, and on this pair it is false.

## Best attempt

The single strongest separating intervention is: ask for the record's own name (read the hidden identifier that is the candidate's name). The observation on L is "L". The observation on R is "R". They differ.
