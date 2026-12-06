# G13 — overlap abstain, and an empty interval

AuthorityEffect: None. This note separates two abstain regions that share a word and not a hypothesis.

The parties share `thickened_affine_boundary_abstains` at `fm/lean/WitnessedDifference/WdpBatch6.lean`, lines 86–92, which this reader opened. The Terms of that theorem are the two inequalities `c1 - eps ≤ y` and `y ≤ c0 + eps`. On those Terms the classifier returns `ABSTAIN_NO_RULE`. The opened proof shows both branches fail: `y < c1 - eps` contradicts the lower bound, and `c0 + eps < y` contradicts the upper bound.

The overlap interval is the set of `y` obeying both inequalities. If `c0 + eps < c1 - eps`, that set is empty. Emptiness is a fact about the order of `Int`. It does not delete the theorem. An implication whose hypothesis cannot be met is still an implication. It also does not say that some other `y` is decided.

The separated regime has a different abstain region, read off the branches and not given its own theorem in the opened span. Under `c0 + eps < c1 - eps`, a `y` with `c0 + eps < y < c1 - eps` fails the first branch because it is too large, and fails the second because it is too small. That open gap is not the overlap interval. The active card states this gap at `dag/derivations/06_wdp/tfq_0581_wdp_affine_thickening_conjecture.md`, line 45, under the same separation. The slice note `documentation/grok_passes/slice_1_tfq_0581_covering_bound.md`, lines 31–33, says the overlap interval is the abstain set only when separation fails.

What the check does not support:

- Treating `[c1 - eps, c0 + eps]` as a nonempty abstain band in the separated regime.
- Treating emptiness of that band as "the classifier never abstains."
- Calling the overlap theorem a cover, a ceiling, or a jurisdiction fact.
