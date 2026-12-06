# G08

AuthorityEffect: none. This note does not supersede a DAG row or a file under `fm/lean`.

## What the parties can check

The two panels are `(false, false)` and `(false, true)`. Both parties read the first coordinate and ignore the second. On these panels the first coordinate is `false` both times. The second coordinate is `false` on one panel and `true` on the other.

Any reading that is a function of the attended bit therefore returns the same value on both panels. The comparison that asks whether the attended bits differ returns the zero bit `false`. The difference that lives only on the ignored coordinate is not in that shared reading. The panels themselves remain unequal, because the ignored bits differ.

The terms are the two panels, the attended coordinate, and the agreement that both parties use only that coordinate. A reading of the ignored coordinate is a further term. It is not supplied here.

## What the check does not support

It does not support the three-point apartness refusal. That relation is the symmetric edge between `0` and `1` on `Fin 3`, with `2` unused, and it fails cotransitivity (`fm/lean/U1/RelationFoundations.lean` lines 100–123; `fm/lean/PrimitiveVocabulary.lean` lines 114–116). This packet has two panels and one ignored coordinate. It does not state irreflexivity, symmetry, or cotransitivity, and it does not say that no total view can present that edge.

It does not support "the panels are equal" and it does not support "every party misses the difference." A party who is handed the second coordinate sees `false` against `true`. The block is only for the parties who ignore that coordinate.

Switching which coordinate is attended is the neighboring check in G09. This packet does not restate that switch as a wall, a decoder theorem, or an authority claim.
