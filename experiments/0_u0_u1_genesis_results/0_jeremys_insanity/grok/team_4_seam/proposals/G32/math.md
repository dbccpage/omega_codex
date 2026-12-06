# G32 — statement, hypotheses, countermodel

## Statement

Let the carrier be `{false, true}`. Let evaluation send both elements to `true`. Let authorization send each element to itself. Evaluation does not determine authorization: there is no function `f` from Bool to Bool such that `f(evaluation(b)) = authorization(b)` for both elements.

## Hypotheses

The two columns and the two rows are the whole table. Equality of Bool values is the equality the parties use. Determination is factorization through the evaluation column alone. The authorization column is an independently written bit. No policy, digest, site, or grant is supplied. Kernel axioms are not terms.

## Countermodel

countermodel: keep both columns, but read the report as the pair `(evaluation(b), authorization(b))`. Projection onto the second coordinate returns the authorization bit on both rows.

obstructs: the inference from "evaluation does not determine authorization" to "no record the parties can store determines authorization." The failed decoder is a function of the evaluation bit alone. A report that already contains the authorization bit is a different function, and it is not a grant of standing.
