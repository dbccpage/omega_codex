# OWE-6191: Completeness of the Reading F repair catalog under an arity cap

- **Statement** The archival question asks whether all valid two-item responses on R2F give one of five named outputs up to isomorphism. In the full four-constructor item grammar, a third-place form gives a counterexample. The remaining Lean classification question restricts the new forms to arity at most two.

- **Holds On (Terms)** The intake row holds on `recovered_claim_intake_2026_11_16`. The model supplies data 0, 1 and 2, standing requirement (1,2), empty form and instance stores, the permitted items, well-formed separating contexts, item count as the price, and regime isomorphisms that preserve arity and requirements.

- **Discharges / Extends** The archived `five_valid_pairwise_noniso` establishes validity and all ten pair comparisons. The added `catalog_not_exhaustive` settles the unrestricted question negatively. For the restricted question a completeness proof would have to reduce every valid two-item delta to the enumerated placements. S4.2 already classifies the stricter price (2 items, total arity 1).

- **Counterexamples / Excluded Scope** The same item count can pay for unary, binary or ternary forms.

- **Lean / Rust / Receipt Pointers** [New proof text](../../../lean4/OmegaCodexEschaton/ReadingFClasses.lean) · [Compiler receipt](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/verification/reading_f_classes.json) · [Lesson](../../../education/004_u1_genesis/primitives/omega_codex_eschaton/Reading_F_Classes.md). The archived five-way source under `atlas/eschaton/sources/` is no longer in the tree, and that proof file is not a Lake target. The classified placements in the classroom exercise use Python.

countermodel: Add a form of arity 3 and the instance (1,1,1). The context (□,1,1) accepts 1 and rejects 2. Every named representative has a single form of arity one or two.

obstructs: Five valid, mutually non-isomorphic responses cannot exhaust the unrestricted minimum-item comparison. The witness costs three in total new-form arity.
