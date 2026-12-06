# G06

## Statement

Let `D : Bool → Bool → Bool` be `D x y = x`, and let `Z r` hold exactly when `r = false`.

The fixed input `false` is zero against both alternatives, and the alternatives stay apart in the opposite order:

- `Z (D false false)`
- `Z (D false true)`
- `¬ Z (D true false)`

Equivalently, nothingness holds at `false` against the offer of both points, and sameness fails for the ordered pair `(true, false)`.

## Hypotheses

The carrier is `Bool`. The comparison, the zero test, and the offer are the ones just named. The separated order has `true` on the left. Symmetry is not assumed. The packet does not assume that every zero test is equality of the two inputs.

## Countermodel

The stronger reading adds symmetry: `Z (D x y)` implies `Z (D y x)`.

From `Z (D false true)` symmetry gives `Z (D true false)`. That contradicts the third clause. On this carrier the fixed input is one of the two alternatives, so symmetry and "zero against the other point" cannot sit beside that separation.

The same stronger reading is also the wrong import of `fixed_input_zero_can_separate_alternatives`. That statement is about `Fin 3`, keeps symmetry, and refuses transitivity (`fm/lean/PrimitiveVocabulary.lean` lines 43–54). It is not this Bool table.
