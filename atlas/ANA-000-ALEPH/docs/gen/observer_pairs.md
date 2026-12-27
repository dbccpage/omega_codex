# What can you read from a pile of cards?

Put cards A and B into the same red pile. A bears a star and B bears a circle. Ask a friend to return two answers from the pile label alone: the color and the shape. They can recover red. Which shape should they write? Picking either shape makes their answer wrong for one of the original cards.

Now change what counts as an answer. Suppose a star and a circle both count as a “mark.” Then **(red, mark)** works for both cards. You have supplied a rule on the answers as well as a rule for grouping the inputs.

| What you supply | What the factor must preserve | Lean result |
| --- | --- | --- |
| An observer `O`, two questions `f, g` | Both original answers, for every input | `pair_descend_exists_iff` |
| Two cards in the same class with different second answers and a compatible first question | The first answer is recoverable. The pair is blocked. | `view_descends_pair_blocked` |
| An equivalence `S` on answer values | Equivalent answers for equivalent inputs | `descendMod_exists_iff` |
| A comparison `P.delta x y` and the input classes of `O` | Its answer survives replacing either argument by a member of the same class | `cross_delta_iff` |
| An equivalence on comparison values as well | Replacing either input preserves the output class | `deltaDescendMod_exists_iff` |

## Whose classes?

One observer reads the printed letter. Its comparison returns the pair of letters, and its classes distinguish A from B. A second observer puts A and B in one pile. The first comparison works on its own classes. On the second observer's classes, the pair of letters can change even when the pair of piles stays fixed. This is the difference between `DeltaConstant P` and `BinaryCongruent (obsSetoid O) P.delta`. Lean proves both outcomes together in `own_does_not_imply_cross`.

The archive's smallest failure uses two Boolean cards. The comparison returns the first card, and the observer calls every comparison result zero. There is a single pile. Asking which card came first gives different answers for that same pile. For this task the cost is the number of inputs: among carriers of size at most one, every unary question and every binary comparison is constant under allowed substitutions. The two subsingleton proofs cover those carriers, including the empty one. The Boolean example attains the first possible failure.

## Does an update act on all piles?

Start with three cards. “Live” identifies the cards on which the update promises to preserve the observation.

| Card | Live? | Report now | Card after the update | Report afterward |
| --- | --- | --- | --- | --- |
| A | yes | false | A | false |
| B | no | false | C | true |
| C | no | true | C | true |

A and B start in the same pile. To update that pile as a whole, you would have to send it to **both** output piles. The update obeys the preservation rule on every live pair, including A with itself. Lean checks an actual `DiffInterface.StageMaps` with identity and this update, plus a proof that the update has no action on the quotient of all three cards. The archive supplies the stage interface. The three-card proof exercises it.

Within the live subtype a map that preserves liveness and the zero relation acts on the live quotient. Extending that conclusion to the whole carrier requires preservation on every zero-related pair, including a pair with a dormant member. A rule for what becomes live or what gets performed is a further part of a cosmos.

Maintained proofs (`../../../../lean4/OmegaCodexEschaton/ObserverPairs.lean`, historical path, not in current tree) · Archive comparison and stage example (`../../../../lean4/OmegaCodexEschaton/ObserverPairsCompat.lean`, historical path, not in current tree) · Native audit (`primitives__omega_codex_eschaton__verification__observer_pairs.json`, historical path, not in current tree) · Compatibility audit (`primitives__omega_codex_eschaton__verification__observer_pairs_compat.json`, historical path, not in current tree) · Bounded review packet (`primitives__omega_codex_eschaton__live_transition_handoff.md`, historical path, not in current tree)

**Teach-back.** Which field would rule out this update if both A and B were live? Which result lets the red pile answer “mark” even though it cannot answer “star or circle”?
