# Can you still use yesterday’s move?

Lay out three cards, 0, 1 and 2. Your move leaves 0 alone and swaps 1 with 2. At first every card reports gray. You agree to distinguish cards 1 and 2, so you paint 2 blue. Predict the report after the move if all you know is that you started on gray.

| Card | Report now | Card after the move | Report after the move |
| --- | --- | --- | --- |
| 0 | gray | 0 | gray |
| 1 | gray | 2 | blue |
| 2 | blue | 1 | gray |

The paint separates 1 and 2. Those two cards were the only guarded pair, in either order, so the stage now has no active obstruction. Yet a rule operating on gray would have to return both gray and blue. The move still exists on the cards. It has lost its well-defined action on their reports.

## Try repairing the rule

Keep the same cards, the same swap, and the requirement to distinguish 1 from 2. Paint 0 white. Now white goes to white, gray to blue, and blue to gray. All the original maps, including identity, work on these reports.

Could you do this with just two report classes? If you merge 0 with 1, the swap requires that you merge 0 with 2 as well. Transitivity then merges 1 with 2. If you merge 0 with 2 first, the same swap merges 0 with 1. Only equality on the three cards survives. This is a minimum of **three represented classes** for the stated separating and map-preserving task over **equivalence relations on these three cards**. The classroom runner checks all 512 binary relations, including the five equivalences.

## Add a fourth card

Leave the old colors and old moves in place. Give the fourth card any color and send it anywhere. Cards 0 and 1 are still live, both still show gray, and their images still have different colors. They refute the proposed report rule before you touch the fourth card. Lean proves this for any target carrier satisfying those specific conditions. If an extension changes the reports or the action on those cards, test the new terms.

## What the archived closure proofs add

| Question | Result on the stated terms |
| --- | --- |
| When can the original **list of maps** be used after a closure step? | Exactly when each listed map preserves the refined zero relation on live inputs. The list has the same order and entries. |
| What failed in the two-color report? | The present color groups 0 and 1 while their next colors differ. The archived symmetry theorem turns that represented pair into an internal symmetry break. |
| What does the three-color repair recover? | Projecting its classes to the former colors merges two classes. The refined report carries both present and next colors, strictly increases the represented class count, and closes this particular failure. |

The model supplies the cards, liveness, observer, demand and move. The proof checks what those terms permit. It leaves open how any physical system acquires a move or performs a refinement.

Promoted seed (`../../../../lean4/OmegaCodexEschaton/ThreePointMapInvalidation.lean`, historical path, not in current tree) · Repair and extension theorems (`../../../../lean4/OmegaCodexEschaton/ClosureContinuation.lean`, historical path, not in current tree) · Seed audit (`primitives__omega_codex_eschaton__verification__three_point_map_invalidation.json`, historical path, not in current tree) · Repair audit (`primitives__omega_codex_eschaton__verification__closure_continuation.json`, historical path, not in current tree)
