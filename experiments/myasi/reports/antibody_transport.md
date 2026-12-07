# Mistake colour and transport

`AuthorityEffect: None`. This note uses the faithful-report theorem. It does
not add a theorem, and it does not authorize an agent to edit its own checker.

## Retention

A mistake is an edge: one task contains two records and requires different
answers. The map from mistakes to questions stores the address of the witness.
It does not transport the mistake.

The memory read with an incoming question is the pair (fibre of the question,
colour inside that fibre). The fibre is the old report that must stay
recoverable. The colour is the correction. Shared colour means shared
correction. It does not mean the same speaker, the same mistake, or the same
question.

A wrong string with no task domain adds no edge. It may share a colour with a
correct answer.

## Where a mistake generalizes

A mistake at `q` applies to a subset of questions exactly on the colour class
of `q`: every question of that colour, inside every task that meets the class,
requires the same answer. That subset can be large. It is not all questions
unless the colouring is proper on all of them.

Each edge of a five-cycle is a two-colour mistake. The five edges together
need three colours. Recording that each piece was fixed with two values does
not yield a two-valued policy on the cycle.

If a question is a tuple of questions, the conflict graph is the union of the
parts and of any task that reads more than one part. With the part index
visible, the tag cost is the worst part. With one fused report, the cost is
the sum. A task that compares parts can force a colour that no part needed.

## Domains

Take questions inside one question-set, that set inside one domain, and the
domain inside `D`, with no set containing `D`. The decoder cannot be given a
label from outside `D`.

A subset of mistakes generalizes across a subset of domains when its report is
a proper colouring of the induced conflict graph on that subset. Colour classes
are such subsets. One palette works across all of `D` only when its size meets
the chromatic number of that cross-domain graph, or the fibre sum if the domain
must be recovered from one fused report, or the fibre maximum if the domain is
already presented beside the tag.

A five-cycle inside one domain, under a constant domain label, still has tag
cost 3. If the question arrives without its domain, the chromatic count does
not apply.

## Coloured composition

A correct result is an operation whose colour is its report value, or the pair
(domain, tag) when the domain is a side channel. Composition is defined when
the output colour of one operation is the input colour of the next, and no
mistake-edge separates those two occurrences.

A hallucination is an antibody only after it is an edge. The antibody forbids
one identification. The learning step is recolouring after each new edge. The
minimum new memory is a report-value cost. It is a new glyph only when the
memory construction cannot already express that many values.
