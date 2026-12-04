# Pre-bound erasure audit

This source-level audit uses `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207`. The two model replies agree on the primitive right-half reduction and propose a quotient by integral unimodular changes of the chosen row basis. The finite shear example is compiled in the supplement. The general rebasing statements below remain mathematical arguments requiring compilation against the source's actual types.

Keep the ambient row space, lift maps, all conjugate metrics, local integral structures and common normalization fixed. Identify frames y and y'=Ay for A in GL_n(Z), retaining the same embedded integer lattice. Their Gram determinants agree because det(A)=±1. For an `IndexLe` witness u at a particular prime, place and twist, uA^-1 combines y' into exactly the rows produced by uy. The same finite-prime error function e and bound delta can therefore serve, provided the integer casts and scalar actions commute as required by the source definitions. This is the exact transport lemma to compile.

| Source interface | What can descend to the lattice class | What the proof still needs |
| --- | --- | --- |
| `short_forms` | The resulting index predicate. Span is independent of a chosen enumeration. | Pointwise shortness and membership in specified translated images need a suitable-basis witness. A universal norm bound for every basis fails under shearing. |
| `enough_forms` | The joint range and its dimension are basis-free. | One common finite set of translates supplies both the dimension and cardinality-cost estimates. |
| `IndexLe` | The local determinant predicate has the rebasing argument above. | The witness matrices and their finite-prime bounds still require proofs. |
| `exists_family_covolumeSq_le` | Rank, independence, bounded index and the all-conjugates covolume envelope are invariant. | A single family realizes them jointly. This interface already hides individual shortness from its consumer. |
| `integral_forms_long` | Its hypotheses use those invariant quantities. | The lower height comparison, fitted twists and the same common family remain. A pointwise lower bound at one embedding is a different claim. |

For the concrete shear, the original vectors can be short while the sheared second vector is arbitrarily long. A separate coordinate-axes example shows why generic unions of allowed images need not be closed under integer combinations. The actual source's particular image set has not been proved non-closed here. Lack of a closure theorem is an open premise, rather than a positive non-closure receipt.

A sufficient producer would select an independent basis from the short image set, attach its index witness, apply Hadamard, and export a lattice certificate. Its consumer would select a representative and apply `integral_forms_long`. This factors the chosen-basis bookkeeping out of the final comparison. The source already implements much of that boundary through `exists_family_covolumeSq_le`.

The narrow candidate for a further change is to specialize the universal index clause of `short_forms` to the translates and independent family actually selected on this path. Its local determinant argument remains required. All other callers, the cost of new rebasing lemmas, and the complete reachable proof must be checked before claiming a saving. No source-size or declaration-count reduction has been measured in this supplement.
