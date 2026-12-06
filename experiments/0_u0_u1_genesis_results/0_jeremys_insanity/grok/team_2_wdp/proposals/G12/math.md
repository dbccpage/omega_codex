# G12 — statement

For all `c0, c1, eps, e : Int`, if

`c0 + 2*eps < c1` and `-eps ≤ e` and `e ≤ eps`,

then

`classify(c0, c1, eps, c0 + e) = DECIDE_0`

and

`classify(c0, c1, eps, c1 + e) = DECIDE_1`,

where `classify` is the two-branch function of G11.

## Hypotheses

1. Separation: `c0 + 2*eps < c1`. On `Int` this is the same inequality as `c0 + eps < c1 - eps`.
2. Noise bound: `-eps ≤ e ≤ eps`.

Both are required for this implication. The classifier is still defined when either one fails.

## Countermodel

Stronger reading: the same two conclusions hold whenever `-eps ≤ e ≤ eps`, with separation omitted.

Take `c0 = 0`, `c1 = 0`, `eps = 1`, `e = 0`. Then `|e| ≤ eps` holds, and `c0 + 2*eps = 2 < 0` fails.

The only sample is `y = 0`.

- `DECIDE_0` asks `0 ≤ 1` and `0 < -1`. The second conjunct fails.
- `DECIDE_1` asks `-1 ≤ 0` and `1 < 0`. The second conjunct fails.

So `classify(0, 0, 1, 0) = ABSTAIN_NO_RULE`. Neither conclusion of the soundness statement holds.

The same point is also not a false swapped verdict: it is not `DECIDE_1` as a reading of `c0`, and it is not `DECIDE_0` as a reading of `c1`. That negative fact is the other theorem at lines 97–111. It does not restore G12.

## What the countermodel obstructs

It obstructs the inference from a bounded noise sample to a decision. Without `c0 + 2*eps < c1`, the sample of a center may abstain. Boundedness of `e` is not a substitute for separation.
