# What does one arrow account for?

Draw an arrow on a scrap of paper. Put a finger on its start and another on its finish. Now put a bead beside the paper. Which finger touches the bead? Neither does. The arrow accounts for its two ends. To say that the ends account for *every* place, you have to say how you chose the places.

## Send the arrow somewhere

Draw a second arrow. A map must send the first start to the second start, the first finish to the second finish, and an arrow to an arrow. Once you have drawn the target, how many choices are left for the map out of the two-point drawing? Exactly one. Try a target consisting of one dot with a loop. Both fingers now land on that dot. The unique map exists here too. Requiring the target relation to be irreflexive rules out this collapse.

This is **pointed initiality**. “Pointed” specifies the two designated ends in order. “Initial” quantifies over all targets and all maps obeying those terms. The frozen and maintained definitions describe exactly the same property under the translation `initial_iff`. The one-occurrence drawing with unglued ends has that property. A licence involving a third distinct participant requires further data. In the irreflexive licence model, a Boolean carrier cannot supply that participant.

## Flip both ways

Put down any number of pairs of cards. Give each card a partner. Try the rule “my partner’s partner is me, and my partner differs from me” on each tray.

| Tray | Do both laws hold? | Can you start at a card and reach every card in at most one flip? |
| --- | --- | --- |
| Empty | Yes. There are no cards on which a law could fail. | No starting card exists. |
| One pair A ↔ B | Yes. | Yes. Start at either card. |
| Two pairs A ↔ B and C ↔ D | Yes. | No. Starting at A never reaches C. |

Lean calls the occupied, fully covered structure `Unnamed.Ends`. Given a fixed-point-free involution, S2.2 proves exactly when it can be the swap for that structure. Supply an inhabitant, and show for **every** pair that the second point equals the first or its partner. The empty model explains the first term. The two-pair model explains the second. Swapping the two names of an occupied Boolean pair preserves both directed edges of a swap-invariant, irreflexive relation containing either edge. Selecting just one direction supplies extra information.

## Walk around three cards

Join A to B, B to C, and C to A. Every card occurs as an end. Every edge has different ends. Predict whether two colors can give every edge different-colored ends. Color A red. B must be blue and C must be red. The last edge joins two red cards. Starting with blue gives the same contradiction.

| Question | What the proof uses | Lean declaration |
| --- | --- | --- |
| Does one occurrence cover all named places? | Start and finish maps from one token. Every place must equal one of their values. | `supported_one_iff` |
| Can an occupied port be filled from an empty set of occupants? | An occurrence index and the two formal Boolean port positions. A filling must assign a value to both. | `inhabited_edges_need_filling` |
| Does a successful token history contain another datum? | The frozen replay starts from its specified empty state. Both distinct interpreted ends occur in its final token list. For any proposed sole token, the history contains a datum event carrying a different one. | `distinct_recorded_ends_require_token` |
| Does endpoint coverage give a two-coloring? | The three explicit triangle edges cover every vertex and are locally distinct. Lean rules out every Boolean coloring that separates their ends. | `triangle_supported_without_coloring` |

**Teach-back.** On the empty tray, which law forces you to pick up a card? On the four-card tray, what would make your pair cover the other two cards? On the triangle, which check first uses information from more than one edge?

The drawings supply an occurrence, port positions, maps or a history at the points where each is used. These proofs leave open how a physical occurrence could supply those terms.

Native Lean (`../../../../lean4/OmegaCodexEschaton/PointedOccurrence.lean`, historical path, not in current tree) · Frozen comparison (`../../../../lean4/OmegaCodexEschaton/PointedOccurrenceCompat.lean`, historical path, not in current tree) · Native audit (`primitives__omega_codex_eschaton__verification__pointed_occurrence.json`, historical path, not in current tree) · Comparison audit (`primitives__omega_codex_eschaton__verification__pointed_occurrence_compat.json`, historical path, not in current tree)
