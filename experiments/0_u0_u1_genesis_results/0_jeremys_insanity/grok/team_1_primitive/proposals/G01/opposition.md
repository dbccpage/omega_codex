# Opposition to G01

No `prose.md` or `math.md` was on disk. The statement opposed is `Witness.lean` and `example.py`.

## What stays inside the brief

`Difference X R` is `X → X → R`, and `ZeroRelation R` is `R → Prop`. The Lean theorem is that definitional pair and nothing else (`proposals/G01/Witness.lean` lines 8–15). That much matches `fm/lean/DifferenceVocabulary.lean` lines 15–18. An attempt to call those two abbreviations false does not land.

## Where a wider reading breaks

The Python file picks one comparison, Boolean equality, and one zero test, `result is True`, then asserts that the zero test holds exactly when the inputs are equal (`proposals/G01/example.py` lines 6–23). As a check of one example, the asserts match that choice. Read as the meaning of `ZeroRelation`, they are wider than the brief.

That reading fails on a second Bool comparison. Let the result be the left input, and let every result count as zero. Then the zero test holds of `false` compared with `true`, while `false ≠ true`. The same split is the live witness that a constantly true zero test can count distinct raw results as nothing (`fm/lean/PrimitiveVocabulary.lean` lines 56–61). A zero test is a predicate on the result. It is not input equality, and the result type is not fixed as `Bool`.

The abbreviations also do not supply diagonal zero, symmetry, transitivity, an offer, or a wall. Those are further terms, or, in the wall's case, terms this packet does not have (`documentation/grok_passes/grok_passes_0-4_results.md` lines 11–15).
