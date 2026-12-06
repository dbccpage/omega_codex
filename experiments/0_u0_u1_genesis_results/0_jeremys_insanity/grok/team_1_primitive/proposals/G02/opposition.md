# Opposition to G02

No `prose.md` or `math.md` was on disk. The statement opposed is `Witness.lean` and `example.py`.

## What stays inside the brief

Sameness of `x` and `y` is `Z (D x y)`, in that order. The Lean equation is definitional (`proposals/G02/Witness.lean` lines 13–18) and matches `fm/lean/DifferenceVocabulary.lean` lines 22–23. The attempt to refute that equation does not land.

## Where a wider reading breaks

The Python comparison returns the pair `(x, y)` and treats zero as equality of the two components, then asserts that sameness is host equality of the inputs (`proposals/G02/example.py` lines 6–21). That is one kernel-shaped example, the same shape as `kernelObs` at `fm/lean/U1/DiffInterface.lean` lines 54–62. It is not the definition.

Read as "sameness means the inputs are equal," it fails. Let `D x y = x` on `Bool` and let `Z` hold of every result. Then `Z (D false true)` holds and `false ≠ true`. The live constant-zero witness is the same split (`fm/lean/PrimitiveVocabulary.lean` lines 56–61).

Read as "sameness is symmetric," it also fails. Let `D x y = x` and let `Z r` hold only when `r = false`. Then `Z (D false true)` holds and `Z (D true false)` does not. The brief's equation is ordered. Symmetry is an extra term; an observer that carries it as a field is a different record (`fm/lean/U1/DiffInterface.lean` lines 33–39), not this abbreviation.

The equation does not say that sameness is an equivalence, a quotient, or a black-wall report.
