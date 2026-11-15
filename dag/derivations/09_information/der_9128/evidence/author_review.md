# F4 implementing-author review

This review is by the implementing author, not an independent reviewer.

- Read the published section 7.2, F4 ledger row, exact normalization routine and source tests. F4 had no archived Lean theorem. Existing field lemmas and the constructed rational host are reused.
- Checked the 32 full theorem types against the prose. Nonnegativity, positive denominator, candidate multiplicity, empty products and candidate-independent coefficient premises are explicit. The dyadic example is nonconstant, but is not a real exponential construction. OWE-205 remains open.
- Checked the Rust validation order and hard-zero handling against the source. Scores above one are admitted; invalid inputs after a zero are still rejected. Shifted logarithmic normalization preserves the 1100-expert fixture. Tiny positive tails may underflow; no all-input accuracy theorem is asserted.
- The actual Lean oracle computes with Q, independently of the Rust integer products. All 21,297 cases and 13,900 supported cases passed. Canonical fractions, matrix identities, row order, full coverage and final newline are checked; sixteen corrupted tables were rejected. Twelve false Lean variants were rejected after successful original compilation. All five scoped tests passed without skipped tests.
- Initial oracle compilation included unrelated copied F3 helpers; those were removed, and the full exact census subsequently passed. Earlier failed attempts remain in the local logs and the retained initial execution log.
- The published paper, source code and ledger are byte-identical to the pinned LGGR source. No deletion eligibility is granted. Required integration checks are recorded separately in validation.json.

Integration review also corrected the F4 ordered-field edge from DER-9125 to its actual module owner DER-9123, a stale OWED count, and the missing direct Lean/receipt links in the Atlas ledger. The audit is regenerated after these fixes. Initial Atlas failure and pre-repair audit logs are preserved.

Final integration: five scoped tests, 246 distinct graph regressions across successful final target runs, full Lake/Rust builds and all seven required gates passed. Two initial catalog regressions detected absent F4 critique data; the missing records were added with explicit same-author provenance and the affected/remaining targets passed. The source proof, Rust implementation and exact fixture remained unchanged.
