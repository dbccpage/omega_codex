# What comes back after a trip around the square?

Draw a square with 0 and 1 across the top, 2 and 3 across the bottom. Put two buttons on sites 0 and 1. Move one button at a time along an edge to an empty site. Keep the occupied sites in numerical order on your sheet.

```text
0 —— 1       occupied sites during the trip
|    |       01 → 03 → 02 → 12 → 01
2 —— 3
```

Carry a separate card with **two different labels in order**. The four available labels are 0, 1, 2 and 3. When the buttons trade their numerical order, interchange the *label values* 0 and 1 everywhere on the card. Leave 2 and 3 alone. Predict what comes back if the card starts at (0,1). Try again with (2,3).

| Occupied sites | Did the buttons change numerical order? | First card | Second card |
| --- | --- | --- | --- |
| 01 at the start | — | (0,1) | (2,3) |
| 03 | No | (0,1) | (2,3) |
| 02 | No | (0,1) | (2,3) |
| 12 | No | (0,1) | (2,3) |
| 01 again | Yes | (1,0) | (2,3) |

Undo any single move and both cards return to the labels they had before that move. Going all the way around instead can change the card. The action of a closed walk is called **holonomy**.

A **natural section** chooses one card at each configuration and agrees with every allowed move. Choosing (2,3) everywhere works. A **faithful network descent** must keep *every* pair distinguishable within its configuration while identifying it with what returns along every path. Our loop would identify (0,1) with (1,0) in the same configuration. Lean proves that this square has a natural section and has no faithful network descent. The difference is the quantifier: one consistent choice of cards versus preserving all of them.

## What the bridge proves

The maintained square uses observer isomorphisms that transport ordered distinguishable pairs. The archived fidelity network uses attempted translations, a total realization and proofs of both round trips. S3.3 converts each declared observer edge into such a translation. For every forward or backward walk, its archived network path acts on each starting pair exactly as the maintained walk does. This identifies the loop responsible for the result in both descriptions.

## Try forgetting a field

Imagine a record with an operational part and a margin for notes. Give two otherwise identical records different notes. A reader seeing only the operational part receives the same input twice. They cannot reconstruct both originals. In the archived `World` model, changing just the notes leaves four specified results equal after the same event history: operational support, the repair family for the given requirement, the obstruction verdict and the quiescence verdict. Adding the notes to what is read distinguishes the two records.

The maintained `ProjectionFactor` example has an even smaller record: a chart bit and a leftover bit. Projection clears the leftover bit. A step can set it and still leave exactly the same projected picture. No decoder of that picture can recover the leftover bit for every input. These claims concern specified records, moves and questions. The cosmological question still requires terms relating such records to physical observations.

**Teach-back.** Point to a pair that survives all moves, then to a pair that rules out faithful descent. What extra information would distinguish two records in the same operational-support class?

Walk and projection proofs (`../../../../lean4/OmegaCodexEschaton/NetworkFidelity.lean`, historical path, not in current tree) · Source-bound compiler audit (`primitives__omega_codex_eschaton__verification__network_fidelity.json`, historical path, not in current tree)
