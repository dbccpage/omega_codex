# C5

The sum and two-constructor presentations give equivariant copies of the unnamed structure.
The two-proposition subtype has negation as its partner map. Its equivalence to Bool costs a readout.
The Reach checker attains both verdicts on specific inputs. A check of its own rules is still OPEN.

| Statement | Lean name under `Unnamed.Reflective` | Axioms | Status |
|---|---|---|---|
| The sum of two units supplies the same pair | `sum_models_pair` | none | FORCED |
| The constructors of `Option Unit` supply the same pair | `inductive_models_pair` | none | FORCED |
| The two propositions with negation give an equivariant isomorphism exactly when a separating Boolean readout is available | `prop_iso_iff_readout` | propext | PRICED |
| Unique choice into Bool suffices for the proposition readout | `prop_readout_of_unique_choice` | none | PRICED |
| The verdict pair has the C2 bill and both fibres over words are inhabited | `checker_realizes_pair` | propext | FORCED |
| A particular accepted word and malformed word have different verdicts | `checker_distinguishes_inputs` | propext | FORCED |
| The proposition-pair readout is equivalent to unique choice into Bool | `prop_readout_iff_unique_choice` | propext | PRICED |
| The checker’s image with the verdict swap is equivariantly isomorphic to Bool | `checker_image_iso` | propext | FORCED |
| Every member of the image has an input preimage | `checker_image_receives` | propext | FORCED |
| The checker accepts and refuses concrete encoded inputs | `checker_encoded_verdicts` | propext, Quot.sound | FORCED |

## What is owed

- The Boolean door is `boolModel`, with `Bool.not`. The sum and option use their
  constructor disjointness. The proposition door uses the subtype consisting of
  `False` and `True`, with membership expressed in `Prop`. Negation preserves
  the subtype, and `propext` proves that double negation returns each member.
  This gives `propModel : Unpointed` directly. Its membership proof cannot be used as
  a branch in a function returning a Boolean. `PropReadout` is the exact
  extra requirement for isomorphism in C2's equivariant class. OPEN is a
  derivation of `PropReadout` from the allowed host axioms alone or a separation
  result for that principle. The exact price is `UniqueChoiceBool`, via DER-400’s decided-proposition
  readout. A readout of all propositions is a larger task.
- Every carrier and operation is supplied by a Lean presentation. For this
  experiment reflection means representation of the host distinction by the
  same bill, with equivariant isomorphism where proved. OPEN is a host-general
  theorem relating an independently specified first distinction to the bill.
- DER-702 proves soundness and completeness for `check`. DER-703 proves the
  encoded-input interface for `checkWord`. C5 borrows those definitions and
  fixtures. The image consists of those verdicts with an inhabited input fibre. The
  accepted and refused fixtures define its swap and isomorphism. Both verdicts
  also occur on encoded inputs. The negative case supplies valid moves and a
  different requested target. No
  symmetry on input words is asserted. OPEN is a verified encoding of the
  checker as an object-language rule system, an interpretation of those rules,
  and a theorem that, for every well-formed input, running the encoded checker
  produces the same verdict as `checkWord`. A theorem on an encoded certificate
  for that implementation would check the chosen specification and inputs under
  the host. Soundness of the host and closure under its own diagonal would
  require further statements.
- Lawvere gets fixed points of endomaps from a weakly point-surjective evaluator in a cartesian closed setting. With free exchange the diagonal gives an obstruction to that evaluator. DER-17 proves a Boolean version of non-exhaustion. The reflection here asks for an isomorphism of presentations. [Lawvere](https://www.tac.mta.ca/tac/reprints/articles/15/tr15abs.html)
- Spencer-Brown's re-entry puts a form back into its own distinction. Under a two-state alternation the individual values move, while the two-state structure is preserved. [Re-entry discussed by Kauffman](https://www.zu.de/lehrstuehle/soziologie/assets/pdf/R17_Gelegenheiten.pdf)
- Kauffman's imaginary value is an eigenform supplied by an enlarged interpretation of the recursion. The proposition and checker comparisons here require concrete equivariant maps. [Time, Imaginary Value, Paradox, Sign and Space](https://homepages.math.uic.edu/~kauffman/TimeParadox.pdf)

## Existing work

Sources are Omega Codex main at `0fe1da579f0bb67baf650fe6ee79447f995c61bc`
and C2 at `58951621`. DER-401 supplies `sum_two`, `prop_two`, `propSetting_a`,
`bool_two` and `option_two`. DER-400 supplies `UniqueChoiceBool`. C5 tests
the three presentations in C2's equivariant class. The checker witnesses come
from `Computation.ReachCertificate`.

The [review statement mutations](../C6/review_mutants.md) cover the additional theorems in this slice.
