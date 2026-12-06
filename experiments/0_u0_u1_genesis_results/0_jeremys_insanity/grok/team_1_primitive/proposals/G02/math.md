Statement. Sameness of `x` and `y` means `Z(D(x, y))`.

Hypotheses. `D` and `Z` are supplied. No diagonal row, no symmetry, and no transitivity are assumed.

Countermodel to the stronger reading that sameness means the inputs are equal, and to the companion reading that a shared zero verdict means the raw results of the two orders are equal. Carrier `Bool`. Let `D(x, y) = x`, and let `Z` hold of every result. Then `Z(D(false, true))` holds, so the ordered pair is sameness, but `false` is not `true`. The opposite order is also sameness, while `D(false, true) = false` and `D(true, false) = true`.

This is the Boolean sheet at `fm/lean/PrimitiveVocabulary.lean` lines 56–61. It supplies no target and no presentation onto a color.
