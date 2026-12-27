# Can repairing a view add a vertex?

Put two dots, 0 and 1, on a sheet. Draw an arrow from 0 to 1. Record the arrow in the asserted, retained and protected lists. Give the reader a declared observation with **zero columns**. The arrow is there, and the current report cannot tell its ends apart.

| Try one block | What changes in the observation? | Occurrences | Retained arrows |
| --- | --- | --- | --- |
| Give one budget unit, add column {0} | 0 belongs and 1 does not | 0, 1 | 0→1 |
| Give one budget unit, add column {1} | 1 belongs and 0 does not | 0, 1 | 0→1 |
| Supply a legal attachment to parent 1 on the original sheet | The four attachment instructions write graph entries | 0, 1, fresh | 0→1, 1→fresh |

The first two rows are exactly the internal menu on the archived `blindPair`. Each clears the obstruction. Compare the four graph lists before and after: occurrences, asserted pairs, retained pairs, protected pairs. Both rows preserve every list entry. The attachment row uses a separately supplied block. It admits the fresh occurrence, asserts its link to the chosen parent, retains the link and protects it.

## When is the sheet obstructed?

Ask four questions about the pair.

1. Is it retained?
2. Is it protected?
3. Is an observation declared?
4. Do the two ends have the same report?

The fourth Boolean field uses a specific convention: before any observation is declared, `zeroDeclP` returns true. The third field then prevents an obstruction. An empty **declared** observation also reports the two ends alike, but now the third field is true. On the sheet above, removing retention, removing protection, withdrawing the declaration or adding a separating column each turns the obstruction off. The archive gives a state for each single omission. The two fields that read the observation cannot both be false. Four separately needed conditions are compatible with this dependence.

## Count the events that grow the graph

A finite passage trace in this lesson can stop, take a block offered by the current internal menu, or execute an attachment. Each attachment supplies a live state with well-formed stores and an existing parent at that particular point. A later step checks the menu or parent **again** at the state it actually reaches.

If the trace contains *a* attachments, **each of the four store lengths increases by exactly *a*.** With zero attachments the lists themselves are identical. Conversely, equality of all four lists at the two ends forces zero attachments. This conclusion covers the declared trace grammar. The standalone passage interpreter also has individual store-writing events.

Choosing the parent matters. On the three-vertex path, attaching a fourth vertex at an end gives another path, with degrees 1,1,2,2. Attaching it at the centre gives a star, with degrees 1,1,1,3. The blocks have equal event counts. The resulting undirected shapes already differ, so a renaming cannot equate their retained arrows. A proposal lists a candidate; replay on a halted sheet leaves it still.

## Where contact and duration enter

- `PrimitiveContact` rules out representing the one-way Boolean arrow `D2` exactly by the complement of an observer's symmetric zero relation. `ContactKernel` supplies a common witnessed-difference entry; the pre-retention sheet still has an empty witness store.
- `ContactBridge` identifies a blocked readout with two inputs sharing an observer quotient point while the requested readout separates them. The supplied observer and readout determine this test.
- `StableContent` proves that on a declared quiescent sheet every retained, protected pair stays separated along every finite passage event list.
- `Horizon` treats another state type and an explicit schedule. Every generated stage is well formed and quiescent. Its four prescribed events take the stage to the next one. The schedule and event interpretation are inputs to this sequence.

A reader can resolve a demand on the two dots already present. To obtain an exact increase in the graph, this model supplies an attachment rule **and** an instance of its execution. The Lean relation records both the parent and the terms of that step. The origin of the first witnessed pair is still open.

Lean trace proof (`../../../../lean4/OmegaCodexEschaton/PassageAttachment.lean`, historical path, not in current tree) · Compiler receipt (`primitives__omega_codex_eschaton__verification__passage_attachment.json`, historical path, not in current tree) · Local readers and capacity (`primitives__omega_codex_eschaton__window_capacity.md`, historical path, not in current tree)
