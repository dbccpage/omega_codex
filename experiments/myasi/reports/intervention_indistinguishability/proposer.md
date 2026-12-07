# Proposer

## Definitions

These definitions are stated before any inference. Later sentences use them as written. They do not rename "admitted evidence."

### 1. Candidate

A candidate is an element of a set C. Two candidates a and b are distinct as elements of C when a ≠ b. Indistinguishability is not identity. Two candidates may remain distinguishable as elements of C -- they are different members of C -- while being indistinguishable under the evidence. Nothing below proves, or is meant to prove, that indistinguishable candidates are the same object.

### 2. Total admitted evidence

Write E(c) for the actor's total admitted evidence on candidate c. Indistinguishable under that evidence means E(a) = E(b). Equality of E(a) and E(b) is equality of the admitted evidence, not equality of the candidates.

### 3. Permitted intervention

A permitted intervention's resulting observation is determined by the already admitted evidence alone. An act whose observation is not a function of E(c) is not permitted. This restriction is part of the definition. Without it the claim would be false, because two candidates with the same E could then receive different answers.

The classes of permitted intervention allowed here are only the following. Each factors through E. None is wider than "a function of E alone."

- Class R: re-present E itself. The intervention returns the already admitted evidence, with no further input.
- Class P: any processing function of E alone. The intervention applies a function p whose only argument is the already admitted evidence, and returns p(E(c)).
- Class Q: a task index supplied from outside, together with an answer that is a function of E alone. The outside index q names which task is asked. The answer is q applied to E(c) only, written g_q(E(c)). The index does not depend on which candidate is present beyond what E already records. If the answer used anything other than E(c) and the outside index, the act would not be permitted.

### 4. Resulting observation

For a permitted intervention i, the observation on c is f_i(E(c)). In class R, f_i is the identity on the admitted evidence, so the observation is E(c). In class P, f_i is the processing function p, so the observation is p(E(c)). In class Q, f_i is g_q for the outside task index q, so the observation is g_q(E(c)). In every class, the observation is fixed once E(c) and the permitted intervention are fixed.

## Premise

Premise (given). Whatever remains indistinguishable under an actor's total admitted evidence cannot be uniquely recovered by processing the available evidence alone.

The spelling in the source was "indistuingishable." The premise is taken with the corrected spelling "indistinguishable," and with the force stated above. "Admitted evidence" stays as written.

## Inference

Assume E(a) = E(b). The candidates a and b are then indistinguishable under the actor's total admitted evidence. They need not be the same element of C.

Take any permitted intervention i. By the definition of a permitted intervention, the resulting observation is a function of the already admitted evidence alone, so the observation on a candidate c is f_i(E(c)).

Then the observation on a is f_i(E(a)), and the observation on b is f_i(E(b)). From E(a) = E(b) it follows that f_i(E(a)) = f_i(E(b)). The two resulting observations are equal.

This holds for every permitted intervention, because every permitted intervention is in class R, class P, or class Q, and each of those classes defines its observation as a function of E alone:

- Class R returns E(a) and E(b), which are equal.
- Class P returns p(E(a)) and p(E(b)), which are equal for any processing function p of E alone.
- Class Q, for any outside task index q, returns g_q(E(a)) and g_q(E(b)), which are equal.

Therefore, whenever E(a) = E(b), every permitted intervention yields the same observation on a as on b. The candidates remain indistinguishable under every permitted intervention and its resulting observations. They remain distinguishable as elements of C if a ≠ b. The argument does not identify them.

## Processing is not unique recovery

Separately: processing the already admitted evidence (class P) is not an observation that names one candidate uniquely.

By the definition of class P, a processing step returns p(E(c)) for a function p of E alone. If E(a) = E(b), then p(E(a)) = p(E(b)). The shared output value is one value. It does not pick out a rather than b, and it does not pick out b rather than a.

The given premise applies directly. What remains indistinguishable under the actor's total admitted evidence -- here a and b, since E(a) = E(b) -- cannot be uniquely recovered by processing the available evidence alone. Class P is that processing. A shared output value is not a unique recovery of one candidate.

The same equality blocks unique recovery in class R and class Q. Re-presenting E returns the same admitted evidence for both. An outside task index answered by a function of E alone returns the same answer for both. None of these observations names one of the two candidates uniquely.

## Illustration

This pair is an illustration only. It is not the proof.

Take two distinct evaluation records, r1 and r2, as candidates, so r1 ≠ r2 as elements of C. Both have admitted evidence equal to the report value "authorize": E(r1) = "authorize" and E(r2) = "authorize", hence E(r1) = E(r2).

A report-only observer is restricted to permitted interventions. Re-presenting the evidence (class R) yields "authorize" for both. Any processing of that evidence alone (class P) yields the same processed value for both. Any outside task index answered as a function of that evidence alone (class Q) yields the same answer for both. The observer does not recover which record is which. The records stay distinct as elements of C. The shared report does not make them the same object.

No finite graph census is used as a proof of the claim. No larger report alphabet, no new glyph, and no claim about S(n) is derived.

## Conclusion

Candidates remain indistinguishable under every permitted intervention and its resulting observations.
