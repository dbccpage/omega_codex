# OWE-3568: Target-relative compression on a represented domain

- **Statement** On a list of natural numbers with a finite family of natural-number questions, the first matching signature representative gives the coarsest adequate report, in the sense of factorization on that list. Adequacy for every family is equivalent to injectivity on list members. On a nonempty list, the number of families in a strict refinement chain is bounded by the domain list length.

- **Holds On (Terms)** The intake record holds on `recovered_claim_intake_2026_11_16`. The formal results supply `D : List Nat`, `Q : List (Nat → Nat)`, decidable equality of the recorded answers, first-match search and the stated strict step relation. Reordering the domain can change the chosen representative. The comparison for a tied refinement counts questions.

- **Discharges / Extends** S1.4 reconstructs the selected archive claims using the maintained signature report, the S1.2 finite decoder, and the archived refinement proofs absent from those owners. The frozen comparison inhabits their original theorem types. OWE-3568 is an open intake record. The evidence is attached for review under the existing terms. DER-109 motivates the comparison with observer redundancy.

- **Counterexamples / Excluded Scope** A question count can tie. Agreement on an empty represented list gives no constraint on inputs outside the list.

- **Lean / Rust / Receipt Pointers** [Original intake review](../integration/source_reviews/tfqm-proof-review-genesis-derivation.md) · [Signature owner](../../../lean4/Reasoning/ObserverResolution.lean) · [Native reconstruction](../../../fm/lean/Math/InformationTheory/RelativeCompression.lean) · [Frozen comparison](../../../lean4/OmegaCodexEschaton/RelativeCompressionCompat.lean) · [Native receipt](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/relative_compression.json) · [Compatibility receipt](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/relative_compression_compat.json) · [Lesson](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/Relative_Compression.md). The intake node has no registered Rust check.

countermodel: On [0, 1, 2], “is it 0?” and “is it 1?” each cost one question and give different two-pile partitions. On the empty list a constant report is fiber-constant for the identity question, although it identifies 0 and 1.

obstructs: The question count cannot determine a unique next partition. Fiber constancy on one supplied list cannot establish global factorization.
