# G07

AuthorityEffect: none. This note does not supersede a DAG row or a file under `fm/lean`.

## What the parties can check

The pair actually used is `(false, false)` and `(false, true)`. The first components are both `false`. The second components are `false` and `true`. The transcript stores only the first component.

That stored bit is the same word for both inputs. A record that is a function of this one bit cannot send the word `false` to both pairs at once, because the pairs are not equal. The second component is the separation. It is not the bit the transcript stored.

The collision, in the sense of one shared report beside two different tasks, is this pair of facts together: equal `Prod.fst`, unequal `Prod.snd`. The brief allows that statement when `Prod.snd` is not itself the shared bit. It is not the shared bit here.

## What the check does not support

It does not support the replay transcript. That transcript is the constant pair `(true, true)` on three histories, and it fails to warrant both parties at the live history (`fm/lean/EncounterPerformance.lean` lines 56–89, restated at `fm/lean/PrimitiveVocabulary.lean` lines 85–90). This packet has no live history, no replay, and no warrant.

It does not support "no one-bit reading can recover the pair." Store the second component instead. The two inputs then produce two different bits, and a function of that bit can return each input. The block is the choice to store only the shared bit.

It does not support a total decoder from a richer report, and it does not say the inputs were the same. Equal stored bits are not equal pairs. This is the same shape as a refused decoder on one colliding pair (`fm/lean/ReportCollision.lean` lines 24–30), restricted to these two pairs and this one stored bit. It is not a black-wall theorem.
