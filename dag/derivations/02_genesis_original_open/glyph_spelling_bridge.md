# Spelling bridge from item cost to glyph types

AuthorityEffect: None.

- Status: **open**
- Derived: no
- Review: `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/genesis_original/03_review_glyph_growth.md`

The chain matches a code-count floor under the term `cap(g) = g`. It does not match an unrestricted glyph-type theorem. The words `a`, `aa`, `aaa` use no fresh type once a length reader and a completion event are supplied. DER-07’s two items are a different ledger.

Task: encode the S(2) to S(3) unary separator as glyph types. Comparison class: fixed one-glyph codewords with no parser state, against variable-length words on `{a}` with a length reader. Cost measure: fresh glyph types.

Conditional lower bound, only inside the first class: one glyph per response item, uniform position-independent decoding, and two distinct items, starting from `{a}`, require at least one new glyph type. The second class meets the same item split at cost 0. The bridge that would price the reader and the boundary, and that would exclude every other encoding, remains open.

- **Boundary & Open Status Note:** Kept **OPEN** (`Status: **open**`, `Derived: no`). Separate from [DER-07](../01_pregenesis/der_07_oq_04_rt_01_arity_cost_uniqueness.md) (`RT-01` zero-unary-weight ledger) and distinct from M1's conditional `OWE-05` bridge under [OWE-05 license](../owe_05_occurrence_license/README.md) (`dag/derivations/owe_05_occurrence_license/pregenesis_bridge.md`).

countermodel: Unary-length codewords `a`, `aa`, `aaa` separate the same items using zero fresh glyph types whenever a length reader and completion event are supplied.

obstructs: Counting single-glyph position-independent codewords cannot yield a general spelling lower bound across stateful or length-based encodings (`glyph_spelling_bridge` stays OPEN).
