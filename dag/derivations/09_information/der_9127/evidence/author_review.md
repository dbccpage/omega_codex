# F3 implementation-author review

Review scope: the 20 actual Lean declarations, published source correspondence, the independent Rust/Lean table, definition/statement changes, graph/Atlas edges and evidence custody. This is not an independent review.

- The generic theorem requires a supplied mean-value witness on every closed subinterval; it does not infer that premise from ordered-field differentiability. DER-9127 is explicitly DERIVED_CONDITIONALLY and points to open OWE-204.
- Derivative uniqueness identifies each secant witness with the given derivative. Strict signs and positive interval length establish strict score order. The crossing itself has no assumed sign; interior stationarity is derived using the existing Fermat proof.
- The rational quadratic constructs midpoint witnesses for all rational pairs, beyond the finite comparison grid. Its unique maximum follows from the same conditional theorem. The endpoint spike has the same interior derivatives but a higher endpoint; Lean rejects its mean-value property.
- The three archived integer proof texts are unchanged after newline normalization. All five reviewed publication/source files match the pinned LGGR revision byte for byte. No existing source proof, receipt or published file is altered.
- Four tests run without a skip gate: 606 independent exact rational records, 33 corrupted tables and 16 changed proof statements/definitions. Passing finite rows do not prove the quantified calculus theorem. Those are separate Lean declarations.
- The original floating-point powers/clipping and 1001-point optimizer are still missing. No source-model completion is inferred from the quadratic example. Real host/derivative compatibility and mean-value existence remain open.
- Required S3 maintenance initially rejected the changed Lake manifest hash. The old receipt is retained. Separate current receipts retain identical theorem statements; changed source paths are only the Lake manifest and receipt-path test adapters. Normal verification passes after explicit recording. No physical or new product work is performed.
- Initial proof API/elaboration errors, receipt-directory failure, stale integration receipt and Atlas/wording registration corrections are reported in validation. None is counted as a successful proof or killed mutant.
