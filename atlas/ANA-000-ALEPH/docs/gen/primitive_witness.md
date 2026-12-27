# When does a mark give you two?

Take one card and draw an arrow from it back to itself. You have drawn an arrow with only one card. Now add the rule “no card may point to itself.” Can your drawing still obey the rule? To draw even one arrow under these terms, its ends must be different.

| What you supply | What Lean gives you |
| --- | --- |
| A type `X`, a relation `r : X → X → Prop`, two designated ends and a term `h : r a b` | A related pair. A one-card self-loop satisfies these terms. |
| The same pair and `Irrefl r` (every self-loop is forbidden) | `a ≠ b`. If the ends were equal, your given arrow would be a forbidden self-loop. |
| Two different labels | You can still choose the empty relation. The labels alone supply no arrow. |
| A rule classifying all pairs as belonging to the same pile | “Different piles” is irreflexive and symmetric. An arbitrary irreflexive symmetric relation need not come from such a classification. |

Here the word *witness* means the supplied term for the relation. A claim that one physical occurrence registered another would also need a meaning for registration and evidence that it happened.

## The third card test

Put down A, B and C. Draw A → B and B → A. Leave C isolated. Try to divide the cards into piles with this rule: two cards have arrows between them exactly when their piles differ.

| Pair | Arrow? | Required piles |
| --- | --- | --- |
| A and C | no | Same |
| C and B | no | Same |
| A and B | yes | Different |

No arrangement works. The first two rows would put all three together. The last demands a separation. The maintained proof rules out **every** setoid on the three-point carrier. The archived proof exhibits the failed transitivity of “no arrow.” The comparison checks that the two representations have the same nine entries.

A further rule repairs this particular inference: when `r x z` holds, every third card `y` satisfies `r x y` or `r y z`. This is **cotransitivity**. Together with irreflexivity and symmetry it makes “no arrow” an equivalence. Supply these laws and Lean gives you the partition relation.

## What survives forgetting an arrow's direction?

On two Boolean cards, draw just false → true. In a second drawing, add the reverse arrow. For any map assigning output labels, a related pair is collapsed in the first drawing exactly when one is collapsed in the second: both tests ask whether the two labels coincide. Before the map, the drawings still answer “does true point to false?” differently. This explains how the same collapse test can hide orientation.

| Lean declaration | Reading |
| --- | --- |
| `selfdiff_consistent`, `meta_diff_without_assertion` | One point supports an asserted loop; distinct Boolean labels support an empty relation. |
| `irrefl_witness_ne`, `candidate_iff`, `candidate_noncollapse` | The archived pointed candidate supplies an actual pair and global irreflexivity. Under these terms its two endpoints cannot both be the image of one point. |
| `D2_S2_collapse_equiv` | One-way and reciprocal Boolean arrows have the same collision verdict for every supplied labeling map. |
| `apart_complement_equivalence`, `isolated_edge_boundary`, `nontransitive_complement` | The positive laws and the three-point obstruction are proved separately. |

Maintained Lean (`../../../../lean4/OmegaCodexEschaton/PrimitiveWitness.lean`, historical path, not in current tree) · Frozen signatures (`../../../../lean4/OmegaCodexEschaton/PrimitiveWitnessCompat.lean`, historical path, not in current tree) · Native audit (`primitives__omega_codex_eschaton__verification__primitive_witness.json`, historical path, not in current tree) · Comparison audit (`primitives__omega_codex_eschaton__verification__primitive_witness_compat.json`, historical path, not in current tree)

**Teach-back.** Which extra term rules out the one-card drawing? Which extra law fails when C is isolated? What did you have to put on the table before either argument could start?
