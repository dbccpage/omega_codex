# Prose

The historical note and the discussion are in `../original/`. This page is a reading. It does not replace them.

## What the pages are

`mark_semantics_note.md` is a post-hoc note. It says its authority effect is none. It names two pictures. Mark I is a sticker: a mark stands for something already sitting behind it. Mark II is the other side of a cut: the mark is the failure of the two sides to be the same. The note then says the second picture is what "the seed" already has. That last step is an interpretation. The note does not derive it.

The note's only finite exhibit is this list: two data, one binary form, one instance `(0, 1)`, and one irreflexivity law. Identifying the two data makes the law fail. That exhibit is real as a finite statement, and it is already the shape of `identified_witness_violates_irrefl` on DER-01. It starts after the two data, the form, the instance, and the law have been supplied. It does not start from the glyph `<>`.

The note also says that forgetting the order of `(0, 1)` returns you to two names for one blob. That sentence is too strong. The symmetric closure still relates `(0, 1)` and `(1, 0)`, still has no loop, and the two data are still unequal. DER-01 already records that S2 is irreflexive and symmetric. The local theorem `forgettingOrderIsNotOneBlob` is the same counterexample on `Fin 2`.

A second sentence is also too strong: if you do not pay `a ≠ b`, then `<ab>` becomes `<a>` again. Failing to show inequality does not, by itself, show equality. This layer does not prove that correction. A Lean proof that `(0 : Fin 2) ≠ 1` uses the equality of `Fin`, which is the apparatus the correction says has not been supplied. The correction stays open. The nearby theorem `meta_diff_without_assertion` in the Genesis `PrimDiff` file shows a different fact: an empty relation on `Bool` can sit beside `false ≠ true`. That is consistent with the correction. It is not the correction.

## The discussion

The discussion of 2026-11-13 records an authorial choice: keep three senses of contrast apart, with the statuses Fugu stated.

- **A**, articulatory: the person writing can tell the glyphs apart. That is a fact about the writing, not a theorem.
- **C**, constitutive: what witness is includes some exclusion. The discussion leaves this open. No profile is constructed.
- **D**, discriminatory: witness itself tells things apart. The record denies this by stipulation. It is not a proof that such an ability is impossible.

The discussion does not adopt the Transfer premise. Transfer says that a contrast you cannot remove from an adequate description is a contrast in the thing described. The bounded response calls Transfer an extra premise. This layer agrees that the text does not derive it. Agreement in prose is not a proof.

The same response offers a short argument that witness requires C. Its second step, that determinate content requires a way witness is not, is the step the response itself marks as contestable. This layer does not accept the argument.

One conditional skeleton inside that response is finite. If Transfer, an ineliminably contrastive articulation, the collapse of C into D, and the denial of D are all taken, the four together are impossible. Drop any one and the three bridge implications have a Boolean model. That checks the bookkeeping of those four labels. It does not show that the bridges are true, and it does not choose which label to drop. The response's own adopted drop is the collapse of C into D.

## Reciprocal constitution

The author proposes that the two sides constitute each other, rather than two finished systems passing something across. The discussion says this is a question, not a mechanism. A loop of implications does not give consistency, truth, or a separation of the two sides. Those three failures are propositional and are checked. They do not answer the author's question.

## The two later notes

The local-noncollapse note says reciprocity alone does not stop the two sides from being one occupant. A self-relation is its own reverse. The finite witness is the relation that holds only of `(0, 0)`: it is symmetric and it has a loop. The note's positive commitment is local anti-co-occupancy: in one incidence the two places do not share an occupant. From that and a related pair, the occupants are unequal. The Lean statement of that implication quantifies over a type that is already there. It does not show that the occupants were constituted by the relation rather than supplied with the type.

The note is right that distinct role names do not yield two occupants. One value can fill both the payer name and the payee name. That is a small model, not a story about employment.

The note says a nonempty exclusion does not pick out self-constitution as the excluded case. The relation that holds only of `(0, 0)` excludes three of the four ordered pairs and still has a loop. So "something is excluded" does not yield anti-co-occupancy.

The cross-incidence note retracts the slogan that this sameness stays inside the relation. It says each incidence constitutes a local nonidentity, and that this local fact does not add up to a countable recurring participant. The second half has a finite model: four poles, each its own filler, local sides unequal, and no equality across incidences. The occupant count in that model is four, not two. The model uses equality of poles. It does not show that the restriction of sameness is forced. The note leaves that choice open, and so does this layer.

The same note says grounding-in-relata is the only premise that would force the local fact to spread. "Only" is not shown. No survey of other premises is given.

## What this paper does not do

It does not define witness. It does not prove that a mark is a cut. It does not prove that the seed contains Mark II. It does not prove that denotation is a container. It does not re-check the sentence "there is no object in `19L57G1` named Mark II" against that repository. It does not re-audit the side-free control or the oriented-boundary closure. It does not insert a DAG node. The provenance record says the authority effect is none, and this layer leaves that in force.

The long initial response is a proposal about constraint, thresholds, and exteriority. Its terms are not fixed finely enough to state in Lean or to check on a finite carrier. Each of those proposals is a separate owed row in the claim table. Sentences the same response withdraws are listed in the adversary note and are not counted as live claims.
