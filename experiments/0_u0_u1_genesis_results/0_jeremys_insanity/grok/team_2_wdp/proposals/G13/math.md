# G13 — statement

For all `c0, c1, eps, y : Int`, if `c1 - eps ≤ y` and `y ≤ c0 + eps`, then `classify(c0, c1, eps, y) = ABSTAIN_NO_RULE`.

If in addition `c0 + eps < c1 - eps`, then no `y : Int` satisfies `c1 - eps ≤ y ≤ c0 + eps`.

The second sentence is emptiness of the hypothesis, not a second classifier theorem. From `c1 - eps ≤ y ≤ c0 + eps` one would get `c1 - eps ≤ c0 + eps`, which contradicts `c0 + eps < c1 - eps`.

## Hypotheses

The abstain implication assumes only the two overlap inequalities. It does not assume separation, and it does not assume that the interval contains a point.

Emptiness assumes the strict separation `c0 + eps < c1 - eps`, equivalently `c0 + 2*eps < c1`.

## Countermodel

Stronger reading: the classifier abstains if and only if `y` lies in `[c1 - eps, c0 + eps]`, so an empty overlap means there is no abstention.

Take `c0 = 0`, `c1 = 5`, `eps = 1`. Then `c0 + eps = 1` and `c1 - eps = 4`, so `1 < 4` and the overlap `[4, 1]` contains no integer.

Take `y = 2`, which satisfies `1 < 2 < 4`.

- `DECIDE_0` asks `2 ≤ 1` and `2 < 4`. The first conjunct fails.
- `DECIDE_1` asks `4 ≤ 2` and `1 < 2`. The first conjunct fails.

So `classify(0, 5, 1, 2) = ABSTAIN_NO_RULE`, and `2` is not in the overlap.

## What the countermodel obstructs

It obstructs the inference from "the overlap interval is empty" to "every `y` is decided." The overlap theorem gives a sufficient condition for abstention. In the separated regime that condition has no witness, and the open gap still abstains by failure of both branches.
