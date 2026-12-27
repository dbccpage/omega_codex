# What is primitive in one arrow between two dots

> After this page you can take a drawing of one arrow apart into its pieces, say which pieces you could rebuild from the others and which you had to bring, and see why the answer depends on which kind of drawings you compare.

**Status note.** The verdict this page explains is a referee answer dated 2026-11-11, written against omega_codex commit `f74d69d`. It and its Lean check file are kept in the repository as a research record, in research/involution_primitive (`../../../../dag/derivations/01_pregenesis/involution_primitive/README.md`, historical path, not in current tree). The check file compiled again on main `ac02099` with no axiom beyond `propext` and `Quot.sound`. It is not yet a registered node: it has no receipt, no mutation test and no entry in the derivation graph. So PROVED on this page means "accepted by Lean in that research file", which is a weaker standing than the registered modules have.

## The toy

Take an index card and a pencil. Draw two dots on the card and draw one arrow from the left dot to the right dot. Say out loud: "this one points at that one." That is the whole drawing. The project calls a drawing like this a pointed witnessed irreflexive relation (WIR), and it asks a plain question about it: which parts did you have to bring, and which parts came for free once you had the others?

The toy matches the mathematics well. It stops matching in one place. A real card has a rim and a table under it. The mathematics asks you to notice that the card itself is something you supplied.

## Play with it

1. Name the pieces. The card is the **paper**. The two dots you chose to talk about are the **pointing**. The arrow is the **relation**. The sentence "there really is an arrow" is the **asserted edge**. The rule "no dot points at itself" is the **no-loops rule**. The fact that the arrow has a direction is the **orientation**.
2. Try to rebuild the pointing from the rest. Draw three dots in a row, with an arrow from dot 1 to dot 2 and another from dot 2 to dot 3. Now point at the first arrow ("this one points at that one"). Then, on an identical card, point at the second arrow. The paper, the arrows and the no-loops rule are exactly the same on both cards. Can you slide, turn or relabel one card into the other so that the pointing matches? No. Dot 3 has no arrow leaving it and dot 1 has no arrow entering it, so nothing can carry one pointing onto the other. The obvious idea, that the arrows themselves tell you where you were pointing, FAILS.
3. Try to rebuild the no-loops rule. Draw two dots, one arrow from dot 1 to dot 2, and add a small loop on dot 2 that points at itself. Compare it with the plain card that has only the one arrow. Both have the same dots and the same pointing. In both, there really is an arrow, the two pointed dots are different, and the arrow is one-way. The cards differ only at dot 2. So none of those facts rules out the loop. The obvious idea, that "there is an arrow, the dots differ and it goes one way" already means "no loops", FAILS.
4. Try to rebuild the arrow from the pointing. If you only promise that the card has no other arrows than the one you pointed at, the arrow is fully determined: it is the smallest drawing that contains your pointed pair. Now the arrow, "there really is an arrow" and the direction all come along. That is a rebuild that works, but only because you narrowed the kind of drawings you allow.
5. Try the reverse. Keep two dots and the pointing, but erase the arrow. The card still shows two dots. It no longer shows an arrow. The pointing does not give you the arrow back in the wide class of all drawings.

## What you just noticed

In the wide class of all drawings you might make, two pieces had to be brought as data, and one piece had to be brought as a rule.

- The pointing (step 2) and the arrows (step 5) are each **primitive** as data: you cannot rebuild either from the other pieces.
- The no-loops rule (step 3) is **primitive** as a rule: dropping it changes the card at one dot only, and nothing else on the card notices.
- The asserted edge and the orientation add no new data. They are statements about the pointing and the arrows you already have.
- The paper cannot be tested at all. Every other piece is described in terms of dots on the paper, so you cannot keep all the other pieces and swap out the paper. Something has to be supplied as a sort of thing with a way to tell its members apart. That is **admitted** (it is what OWE-01 records for the Lean host).

A countermodel is a small example, one you can draw, that keeps most of the pieces and changes one. The three-dot path (the project file calls it `k2_padoa`) and the loop card (`k5_padoa`) are the two countermodels above.

## What the project actually establishes

The verdict (referee answer, 2026-11-11) in plain words, class by class:

- **All pointed relations:** the pointing and the relation are primitive as data. The no-loops rule is primitive as a law. The asserted edge and the orientation add no data. The paper cannot be tested.
- **Single-edge drawings** (the pointed pair is the only arrow): the arrow is rebuilt as the smallest relation containing the pair, and then the asserted edge, no-loops and one-wayness all follow from the pair being two different dots. Whether the pointing itself can be produced as data here is not decided.
- **Occurrence-first drawings** (each arrow is a separate occurrence with its own start and end): the relation is rebuilt as "some occurrence runs from x to y". With unshared ends, the paper and the no-loops rule are rebuilt too. What you supply is the occurrences, one token, and the host's two different values.

**The bill.** Three things are admitted, each with a price:

1. the paper, as a sort of thing with identity (the host; OWE-01);
2. the ordered pair of pointed dots (the price is one broken swap where the pair is symmetric, and nothing where the arrow is one-way);
3. the single negative fact "these two dots are not the same" (the identity register of the project's earlier results).

From these, the relation is the least one containing the pair, and the asserted edge, no-loops and one-way direction follow.

| Statement | Status | Where |
|---|---|---|
| The pointing is not recoverable from paper, arrows and no-loops (path of three dots) | COUNTERMODEL, `k2_padoa` | `WirPrimitiveChecks.lean` (historical path, retired/not in current tree), a research check file, not a registered node |
| No-loops is not recovered from edge, "not the same" and one-way (loop card) | COUNTERMODEL, `k5_padoa` | same research file |
| The least relation containing the pair is irreflexive iff the two dots differ | PROVED in the research check file, `edge_irrefl_iff` | same research file |
| The oriented two-dot card is initial among pointed relations | PROVED, `d2_initial` (DER-102) | `fm/lean/PointedInitiality.lean` |
| Only the identity preserves the oriented pair and the swap is not a pointed morphism of the symmetric one | PROVED, `pointed_rigid`, `swap_not_hom_s2` (DER-102) | same file |
| The paper as a sort with identity | ADMITTED (price: the host) | OWE-01 in `dag/derivation_dag.json` |
| No formulation of no-loops avoids a readout that tells related dots apart | ARGUED, not proved | the verdict (`../../../../dag/derivations/01_pregenesis/involution_primitive/WIR_PRIMITIVE_ANSWER_fable.md`, historical path, not in current tree), in prose |
| Four cells of the nine-readings matrix (A, Bs, Bc, F each implying Bl) priced as equal to Boolean comprehension | PROVED as equivalences in the research check file; the cells themselves stay OPEN | OWE-44 |

## What this does not say

- It does not say "arrows are the foundation of everything". It says which parts of one small drawing must be brought, inside the classes named above.
- The word "primitive" is always relative to a class of drawings. In another class the answer changes (see the three bullets above).
- The research check file compiles under Lean core with `propext` and `Quot.sound` only. That checks the written statements, not any claim outside them.
- Every claim is a formal distinction or a structural statement. Nothing here is an operational specification or a performed witnessing.
- Whether the pointing can be produced as data for single-edge drawings, and whether some formulation of no-loops avoids a readout, are open (sections 5 and 6 of the verdict). So is the status of the four OPEN cells (OWE-44) and the registration of the new statements in the DAG, which would need agreement.
- Only carriers in Lean universe 0 were checked. Conjecture only, not checked: a points-free formulation still keeps identity as a constant.

## Try this next

Draw the symmetric card (two dots, an arrow each way) and try to say which dot is "first". Notice that swapping the dots leaves the card unchanged, so any choice of "first" costs you that swap. Then draw one arrow only and notice the choice is already made for you. Hint: this is the price described in the bill, item 2.

## Words used here

- **Pointing:** the choice of one ordered pair of dots to talk about.
- **Relation:** the set of all arrows on the paper.
- **Asserted edge:** the statement that the pointed pair really has an arrow.
- **Irreflexive:** no dot has an arrow to itself.
- **Orientation:** the arrow goes one way and not back.
- **Primitive:** cannot be rebuilt from the other pieces, within a stated class of drawings.
- **Admitted:** supplied on purpose, with a named price.
- **Countermodel:** a small example that keeps some pieces and changes one, showing the piece was not implied.

## Where this lives

- Pointed initiality (DER-102) (`../../../../lean4/WitnessedDifference/PointedInitiality.lean`, historical path, not in current tree)
- Occurrence ladder, which feeds the occurrence-first class (DER-86) (`../../../../dag/derivations/01_pregenesis/foundation_notes/occurrence_ladder.md`, historical path, not in current tree)
- [Derivation graph with OWE-01, OWE-44, DER-102, DER-103, DER-112](../../../../dag/derivation_dag.json)
- [Status words](how_we_know__status_words.md)
- The verdict (`../../../../dag/derivations/01_pregenesis/involution_primitive/WIR_PRIMITIVE_ANSWER_fable.md`, historical path, not in current tree), the question it answers (`../../../../dag/derivations/01_pregenesis/involution_primitive/WIR_PRIMITIVE_PROMPT.md`, historical path, not in current tree) and the Lean check file (`../../../../fm/lean/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean`, historical path, not in current tree), a research record, not a registered node
