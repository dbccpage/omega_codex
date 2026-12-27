# The flip that undoes itself, and the ladder of occurrences

> After this page you can explain why a flip that undoes itself was judged "derived, not primitive", and why the project separates "a relation holds" from "this particular occurrence of it happened".

## The toy

Part one: a light switch, or a coin you flip over on a table. Flip it once and it changes. Flip it again and you are back where you started.

Part two: a printed page with the word "the" on it many times. Count the printings. Then ask how many words there are.

The switch matches the mathematics in "twice is back". It does not match in one way: a real switch has an ON side and an OFF side that you can tell apart by looking. The mathematics asks whether "twice is back" alone can promise two different sides.

## Play with it

1. Flip a coin over twice. It is back. Write the rule: "flip, flip, nothing".
2. Now imagine a coin that cannot be flipped at all, a flip that does nothing. Does "flip, flip, nothing" still hold? Yes, trivially, because doing nothing twice is nothing. The rule is satisfied by a coin with no two sides. The obvious idea, that the rule forces two different states, FAILS.
3. Now put a coin on the table. To say "this flip really changes something" you needed two different states to start with (heads and tails) and a table that holds them. You brought those, the flip did not.
4. Take two dots on a card with an arrow from the left one to the right one. Try to build that arrow out of flips. A flip sends left to right, but it also sends right to left. Whatever a flip connects, it connects both ways. You cannot get a one-way arrow this way. FAILS.
5. Now go to the printed page. Circle every "the". Count your circles. Then count how many different words you circled. Underline one printing and ask: is this the same as the one three lines up, or only another copy of the same word?

## What you just noticed

- A flip that undoes itself is an **involution**. The rule "twice is back" is a law. A law alone does not say the flip does anything. To say the flip really moves something you need an extra fact, that the two states differ. The project keeps a law and the extra "it is not trivial" fact apart.
- A flip always works both ways, so it can never give a one-way arrow. The project calls this "loses orientation": the flip only sees the symmetric version of the arrow, where each end points back.
- The word "the" is one **type**. Each printing is a **token**. Counting printings and counting words give different numbers, and the number of printings is invisible if you only ask "is the word on the page?".
- Saying "the arrow holds" is different from saying "this particular occurrence of the arrow happened". The project builds a ladder to keep the rungs apart.

## What the project actually establishes

Part one, the flip. The involution trial and its Lean file are kept as a research record in research/involution_primitive (`../../../../dag/derivations/01_pregenesis/involution_primitive/README.md`, historical path, not in current tree). They are not a registered node.

| Statement | Status | Where |
|---|---|---|
| The involution is derived, not primitive. It is the symmetry of the witnessed difference, and the law alone admits the do-nothing flip | PROVED in the research trial file (26 theorems; the axiom report for all of them shows `propext` and `Quot.sound` only), verdict in prose ARGUED | `FINDINGS.md` (historical path, retired/not in current tree), research record |
| A flip needs a carrier and two distinct relata before it can move anything; going the other way, two different dots plus decidable equality give a flip that leaves every other dot alone. Decidable equality is enough for this; it is not shown to be needed | PROVED (trial file, `wir_gives_invol`) | `InvolutionPrimitiveTrial.lean` (historical path, retired/not in current tree), research record |
| The oriented two-point card is initial, the symmetric one is not, and the swap preserves the symmetric relation but is not a pointed morphism | PROVED, `d2_initial`, `s2_not_initial`, `swap_not_hom_s2` (DER-102) | `fm/lean/PointedInitiality.lean` |
| Most of the trial's mathematics was already in the older Genesis files; only the framing and the double-cover link were new | ARGUED in the audit | `EXISTING_WORK_AUDIT.md` (historical path, retired/not in current tree), research record |
| In the later primitive verdict the flip comes back as derived: its relation is symmetric, never one-way | PROVED (`half_symm`, `half_never_oneway`) in the research check file | `WirPrimitiveChecks.lean` (historical path, retired/not in current tree), research record |
| Which sign (boson-like or fermion-like) a flip carries is not chosen by its laws | PROVED that the laws allow both, `character_laws_do_not_force_nontrivial` (DER-330); picking the sign is ADMITTED (needs a supplied nontriviality) | `fm/lean/Math/WitnessedDifference/ExchangeSignCharacter.lean`, taught on [page 4](04_the_sign_character.md) |

Part two, the ladder. This one is in the repository (DER-86). The module `fm/lean/Studies/OccurrenceLadder.lean` has 91 declarations, 54 of them theorems, with axioms within `propext` and `Quot.sound` (the doc's own count). The ladder has five steps:

```
asserted difference -> irreflexive difference -> readout separation
  -> recorded occurrence -> retained observable consequence
```

| Statement | Status | Where |
|---|---|---|
| The relation "W a b" is the truncation of the witnessed occurrences: it forgets which occurrence and how many (`W_is_truncation`) | PROVED | `fm/lean/Studies/OccurrenceLadder.lean` |
| Two distinct occurrences can give the same relation (`multiplicity_invisible_event`) | PROVED | same file |
| Whether a second occurrence happened cannot be read off the relation and the readout (`second_occurrence_not_decodable_from_W_Q`) | PROVED | same file |
| A readout that separates, with no occurrence, is not witnessing; an occurrence with a blind readout is not witnessing either (`possible_not_witnessed`, `occurred_not_witnessed`) | PROVED | same file |
| An event-time receipt persists across later steps (`witnessedAt_persists`) | PROVED | same file |
| A minimality theorem for the witness schema | OWED (no comparison class or cost measure fixed) | `docs/occurrence_ladder.md`, Open |
| What makes an `Occurred` proof evidence of an actual event | OWED | same, Open |

## What this does not say

- "Derived, not primitive" is a verdict within the project's chosen setting. It says what you must bring beside the flip, not that flips are unimportant.
- The ladder is a sufficient, explicitly admitted witness schema, not a proved minimum. The doc says "minimum" there only means each listed admission is needed relative to its model.
- The model supplies an `Occurred` predicate. Inside the formal system this marks where an occurrence is supplied. It does not show that anything physically happened.
- A receipt is a formal record. It does not show that a readout was physically performed. The doc says the slice does not claim any physical or performed witnessing.
- The toy "the" has a token count. The mathematics deliberately builds no occurrence count into its definitions.
- The flip page's claims about orientation belong to the symmetric relation only. They say nothing about physical flipping.

## Try this next

Take a card with two dots and two arrows, left to right and right to left. Flip the card over. Is the picture unchanged? Now try the same with the one-arrow card and see what a flip does to it. Hint: the first card is symmetric and the second is not, so only the first is built from flips.

## Words used here

- **Involution:** a move that undoes itself when done twice.
- **Law versus nontriviality:** the rule "twice is back" versus the extra fact that the move changes something.
- **Type and token:** a kind of thing, and one particular occurrence of that kind.
- **Occurred:** a supplied statement that an event happened.
- **Readout:** a way of telling two things apart, such as a label.
- **Truncation:** forgetting which occurrence and how many, keeping only that one exists.
- **Receipt:** a stored record of the readout in force when an event was recorded.

## Where this lives

- Occurrence ladder document (`../../../../dag/derivations/01_pregenesis/foundation_notes/occurrence_ladder.md`, historical path, not in current tree)
- Occurrence ladder Lean module (`../../../../lean4/OccurrenceLadder.lean`, historical path, not in current tree)
- Pointed initiality (`../../../../lean4/WitnessedDifference/PointedInitiality.lean`, historical path, not in current tree)
- [Derivation graph, DER-86 and DER-102](../../../../dag/derivation_dag.json)
- [Previous page, what is primitive](03_what_is_primitive.md)
- The involution findings, the existing-work audit and the primitive verdict (`../../../../dag/derivations/01_pregenesis/involution_primitive/README.md`, historical path, not in current tree), a research record, not registered nodes
