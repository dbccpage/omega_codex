# Swarm3 pilot evidence for the swarm design

**AuthorityEffect** `None`

These notes record the finite controls that informed the design. The pilot summaries describe earlier exact Rust and Lean work on pinned inputs. The proposed swarm needs its own verifier and run receipts.

## TFQ-2520

The denominator-10 finite Bell model in the pilot has 22 allowed local sections. The pilot records compatible families anchored at each of those sections over both ℤ and ℤ₂, and an exact global search with zero compatible assignments out of 256. The tested implication from compatible families to global support therefore fails for this carrier.

The pilot also checked a literal transcription of a published path. The referenced `(1,0)` section is absent from the stated context. Moving the expression to the intended context produces a different, checked witness. The proposed checker should preserve the original context, coefficient system, and demanded readout in each receipt.

## DER-10568

The pilot reported 27,073 distinct catalogue members versus 27,109 active reviewed nodes in the comparison snapshot. It also found 259 single-member source-group rows and zero nonempty `graph_links` entries across 8,526 catalogue rows. Those three checks require their own predicates and source bindings.

The proposed catalogue checker should keep the compared snapshot identities explicit, differentiate cardinality from unit kind, and enumerate link coverage independently of header prose.

## Local source records

The original pilot READMEs remain in the relocated local experiment archive. Their SHA-256 digests identify the bytes summarized here.

| Local record | SHA-256 |
| --- | --- |
| `swarm3/tfq2520_vector_pilot/README.md` | `19a90b83379ee8f6b69be42ac079d3d44291f1c3cc70b994377e4112fecf0717` |
| `swarm3/der10568_unit_catalogue_pilot/README.md` | `5e770400a4d76ced74c9f2927ce575e433e6113947647b96c95798f655b2f200` |

[Swarm3 review and replay record](swarm3/review_293.md) provides the separately tracked phase-kernel case and proposal workflow.
