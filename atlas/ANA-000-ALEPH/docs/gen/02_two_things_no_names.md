# Two Things, No Names

> After this page you can picture two things that are different from each other before either has a name. You will see why you can say "these two differ" without being able to say "this one is the first".

## The toy

Take two identical coins, or two identical beads, and put them on a table. They are the same size, the same colour, the same wear. Put them a hand apart. You also need a few small stickers, and a pen. Ignore the heads side of a coin: the mathematics below has no heads or tails, only "two positions".

## Play with it

1. Look at the two coins. Say out loud: "there are two". Then say: "this one is not that one". Both sentences feel fine. Nothing was labelled.
2. Close your eyes. Ask a friend to swap the coins, or leave them. Open your eyes. Try to say whether they were swapped. You cannot, because nothing marks either coin.
3. Now try to answer: "which one is the first coin?" Look for anything on the table itself that decides it. There is nothing. Any answer you give is a choice you made.
4. Put a sticker on the left coin and call it "first". Notice what happened. The sticker did the work. The two coins did not tell you. If a friend had put the sticker on the right coin, the table would be just as happy. This is the step that fails: you cannot get a label on one side without adding something.
5. Pick up the pair and ask a question that does not need labels: "are these two the same coin, or two coins?" Do the same with one coin: point at it twice and ask "same or different?" The answer for the pair is "different". The answer for the one coin pointed at twice is "same". Swap the coins and ask again. The answers do not change.
6. Now the walking game. Stand at one coin. Describe how to get to the other: "move across". Stand at the other coin. The instruction is the same: "move across". You never needed to know which coin you started from.
7. Last, draw an arrow between the coins with a pen. Now the two sides are no longer interchangeable: one end has the tail, one has the head. That arrow is an extra thing you drew.

## What you just noticed

A question about **one coin at a time** ("is this the first one?") cannot get different answers for the two coins unless something extra is added. A question about **a pair** ("same or different?") can be answered, and keeps the same answer if you swap the coins. The first kind is a **unary** question. The second is a **binary** question. The pair question works because it never asks which side is which.

Each coin has exactly one other coin. Call it its **counterpart**. The counterpart of the counterpart is the original. No coin is its own counterpart.

"Move across" is the same instruction from both coins. A set of positions with a move like that, where you can get from any position to any other in exactly one way, is called a **torsor** (rhymes with "forsaw"). It is like knowing two houses are next door to each other without knowing either address. The move is known. The starting address is not.

## What the project actually establishes

All items below are about the two-position set called Bool in Lean. Its two members, false and true, are just a presentation of two positions. The project says they have no privileged role.

| Plain statement | Status | Name and file |
|---|---|---|
| Two positions are "different" exactly when they are not equal. The same-or-different answer for a pair is unchanged if both are swapped. | PROVED | `difference_correct`, `binary_difference_swap_invariant`, `fm/lean/PrimitiveDifference.lean` |
| Any one-coin question whose answer is unchanged by the swap gives the same answer for both coins. | PROVED | `no_invariant_unary_separator`, `fm/lean/PrimitiveDifference.lean` |
| Each position has one counterpart. Doing it twice returns you. No position is its own counterpart. | PROVED | `counterpart_involution`, `counterpart_ne`, `counterpart_unique`, `no_swap_fixed_participant`, same file |
| Every map that keeps all the same-or-different answers unchanged (both ways) commutes with taking the counterpart. | PROVED | `counterpart_equivariant`, same file |
| The only maps that preserve the two-position difference are "leave alone" and "swap". | PROVED | `S2_automorphism_iff`, `fm/lean/TorsorAndOperations.lean` |
| With a one-way arrow instead (a pair with a tail and a head), the only map that preserves it is "leave alone". The two ends are then distinguishable. | PROVED | `D2_automorphism_trivial`, `fm/lean/TorsorAndOperations.lean` |
| The two-element group (leave alone, swap) acts on the two positions. The swap leaves no position where it was, and any position reaches any other. The step from x to y is unique, and it is the same step if you swap both. | PROVED | `c2Act_free`, `c2Act_transitive`, `c2Displacement_spec`, `c2Displacement_unique`, `c2Displacement_swap_invariant`, same file |
| A position pair is "different" exactly when its step is the swap. | PROVED | `c2Displacement_nonid_iff_S2`, same file |
| The starting assumptions (Lean core as the host, an admitted different pair, and for the torsor file a symmetric closure and composition of maps) are taken on purpose. | ADMITTED | listed as unpriced inputs for DER-01 and DER-02 in `dag/derivation_dag.json` |

## What this does not say

- It does not say any physical object, observer or mind performs the "same or different" test. The project states that no physically executing observer is supplied.
- It does not say the two sides have no difference at all. It says there is a swap-proof way to say "they differ", and no swap-proof way to name one side.
- The result is for exactly two positions. A larger symmetric set need not have a unique counterpart (the project says so about its own result).
- The Lean statements use types, equality and a formal logic that are assumed from the start. They are not derived from a bare mark.
- This is a formal distinction and a structural fact. It is not a recorded observation, and it is not a claim about how anything is built.
- Whether the word "self-witnessing" fits is described in the source as a proposed criterion, not a theorem.

## Try this next

- Use three identical coins in a triangle. Is there a swap-proof way to name one coin? Try to find a move that keeps the picture the same and still sends one coin to a different one. Compare with the two-coin case.
- Replace the coins with a one-way arrow, as in step 7, and list every way to move the two ends onto themselves that keeps the arrow pointing the same way. Then count again without the arrow.

## Words used here

- **Position**: one of the two interchangeable places in the pair.
- **Swap**: exchanging the two positions.
- **Counterpart**: the one other position, given a position.
- **Unary question**: a question about one position at a time.
- **Binary question**: a question about a pair of positions.
- **Invariant**: unchanged when you swap.
- **Torsor**: positions with a move that takes any one to any other in exactly one way, with no start marked.
- **Displacement**: the move that takes position x to position y.

## Where this lives

- Symmetric difference without a preferred participant (`../../../../dag/derivations/01_pregenesis/der_01/evidence/symmetric_primitive_difference.md`, historical path, not in current tree)
- `PrimitiveDifference.lean` (historical path, retired/not in current tree)
- `TorsorAndOperations.lean` (historical path, retired/not in current tree)
- Receipt for PrimitiveDifference (`../../../../dag/derivations/01_pregenesis/lean_receipts/primitive_difference_verification.json`, historical path, not in current tree)
- Receipt for TorsorAndOperations (`../../../../dag/derivations/01_pregenesis/evidence/lean_receipts/torsor_and_operations_verification.json`, historical path, not in current tree)
- [Derivation graph (DER-01, DER-02)](../../../../dag/derivation_dag.json)
- Next page: [The mirror](02b_the_mirror.md)
