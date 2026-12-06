# Opposition to G03

No `prose.md` or `math.md` was on disk. The statement opposed is `Witness.lean` and `example.py`.

## What stays inside the brief

If `Z (D x x)` and not `Z (D x y)`, then `x ≠ y`. The Lean proof uses the diagonal hypothesis at that `x` only: assume `x = y`, rewrite, and the off-diagonal failure contradicts the diagonal zero (`proposals/G03/Witness.lean` lines 21–27). That is the same one-step shape as `noSameness_ne` (`fm/lean/DifferenceVocabulary.lean` lines 28–33). The Bool example with equality-as-result and zero-as-`true` does separate `false` from `true`. The implication, read in this direction, stands.

## Where a wider reading breaks

The converse is wider than the brief and fails. Inequality of the inputs does not yield an off-diagonal failure. On the G04 relation, the result is the left input and every result counts as zero, so `Z (D false true)` holds while `false ≠ true` (`fm/lean/PrimitiveVocabulary.lean` lines 56–61). There is no converse `Sameness → x = y` in the pass note (`documentation/grok_passes/grok_passes_0-4_results.md` lines 16–18).

Dropping the diagonal hypothesis is also wider, and it fails in the other direction. On the one-point carrier, `D` returns `()` and `Z` is constantly false. Then `Z (D () ())` fails while `() = ()` (`fm/lean/PrimitiveVocabulary.lean` lines 35–39). Not-zero at the self-comparison is not host inequality. That boundary is G05's statement, not a strengthening of this one.

The Python helper returns the host test `x is y` (`proposals/G03/example.py` lines 4–17). That checks Bool equality under a zero test that accepts `True`. It does not show the implication for an arbitrary result type, and it does not show `Z (D y x)`. The general Lean statement is the one that matches the brief. A reading that replaces it by this Python equality does not.
